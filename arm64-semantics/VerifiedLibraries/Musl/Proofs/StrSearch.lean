/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.ABI
public import ProofLib.Object.Types
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
public import VerifiedLibraries.Musl.Proofs.Pure.StrSearch
public import VerifiedLibraries.Musl.Proofs.StrSearchAtoms

import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.ShallowHelpers
import VerifiedLibraries.Musl.Generated.StrrchrV4
import VerifiedLibraries.Musl.Generated.StrstrV4

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.StrrchrV4
open VerifiedLibraries.Musl.Generated.StrstrV4

/-! ## Public specifications -/

public section

/-- `strrchr(ptr, ch)` over a NUL-terminated buffer `s ++ 0#8 :: tail` (`0#8 ∉ s`). -/
@[expose] def strrchrPaddedSpec (ptr : BitVec 64) (dq : Dfrac)
    (s tail : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
      ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (s ++ 0#8 :: tail)
  post := fun rb rb' =>
    ⌜rb'.x0 = strrchrPtr ptr (rb.x1.truncate 8) s⌝ ∗
    ptsTo ptr dq (s ++ 0#8 :: tail)

/-- `strrchr(ptr, ch)` over an exact NUL-terminated buffer `s ++ [0#8]` (`0#8 ∉ s`). -/
@[expose] def strrchrSpec (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
      ptr.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (s ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = strrchrPtr ptr (rb.x1.truncate 8) s⌝ ∗
    ptsTo ptr dq (s ++ [0#8])

theorem strrchrPaddedSpec_frameX16 (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    (strrchrPaddedSpec ptr dq s tail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strrchrPaddedSpec_frameX30 (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    (strrchrPaddedSpec ptr dq s tail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strrchrSpec_frameX16 (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    (strrchrSpec ptr dq s).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strrchrSpec_frameX30 (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    (strrchrSpec ptr dq s).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Atom-ID remapping for `strstr`: maps `strstrCanonAtom.id ↦ strstrId` and
`memFindCanonId ↦ findId`, leaving all other atom IDs unchanged. -/
@[expose] def strstrIdMap (strstrId findId : AtomId) (id : AtomId) : AtomId :=
  if id == strstrCanonAtom.id then strstrId
  else if id == memFindCanonId then findId
  else id

/-- Callee contract for Zig's internal `mem.find` sret helper called by `strstr`
over disjoint NUL-terminated buffers `hay ++ 0#8 :: hayTail` and `needle ++ 0#8 :: needleTail`. -/
@[expose] def memFindSretSpec (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) : AbiSpec where
  stackNeed := findStack
  pre := fun rb =>
    ⌜rb.x1 = hayPtr ∧ rb.x2 = BitVec.ofNat 64 hay.length ∧
      rb.x3 = needlePtr ∧ rb.x4 = BitVec.ofNat 64 needle.length ∧
      hay.length < 2 ^ 64 ∧ needle.length < 2 ^ 64 ∧
      rb.x0.toNat + 16 ≤ 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 16 ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)
  post := fun rb _ =>
    (∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
      ⌜pad7.length = 7 ∧
        match findSubsliceIdx? needle hay with
        | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
        | none => (foundByte &&& 1#8) = 0#8⌝ ∗
      ptsTo rb.x0 .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)) ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)

/-- Callee contract for Zig's internal `mem.find` sret helper when `hay` and `needle`
live (possibly overlapping) inside a single buffer `buf` at `base`. -/
@[expose] def memFindSretSameBufSpec (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) : AbiSpec where
  stackNeed := findStack
  pre := fun rb =>
    ⌜rb.x1 = base + BitVec.ofNat 64 hayOff ∧ rb.x2 = BitVec.ofNat 64 hay.length ∧
      rb.x3 = base + BitVec.ofNat 64 needleOff ∧ rb.x4 = BitVec.ofNat 64 needle.length ∧
      hayOff + hay.length ≤ buf.length ∧ needleOff + needle.length ≤ buf.length ∧
      buf.extract hayOff (hayOff + hay.length) = hay ∧
      buf.extract needleOff (needleOff + needle.length) = needle ∧
      hay.length < 2 ^ 64 ∧ needle.length < 2 ^ 64 ∧
      rb.x0.toNat + 16 ≤ 2 ^ 64 ∧ base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 16 ∗
    ptsTo base dq buf
  post := fun rb _ =>
    (∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
      ⌜pad7.length = 7 ∧
        match findSubsliceIdx? needle hay with
        | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
        | none => (foundByte &&& 1#8) = 0#8⌝ ∗
      ptsTo rb.x0 .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)) ∗
    ptsTo base dq buf

/-- `strstr(hayPtr, needlePtr)` over disjoint NUL-terminated buffers with trailing bytes. -/
@[expose] def strstrPaddedSpec (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + findStack
  pre := fun rb =>
    ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧ 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)

/-- `strstr(hayPtr, needlePtr)` over exact disjoint NUL-terminated buffers. -/
@[expose] def strstrSpec (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay needle : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + findStack
  pre := fun rb =>
    ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧ 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo hayPtr dqHay (hay ++ [0#8]) ∗
    ptsTo needlePtr dqNeedle (needle ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗
    ptsTo hayPtr dqHay (hay ++ [0#8]) ∗
    ptsTo needlePtr dqNeedle (needle ++ [0#8])

/-- `strstr(base + hayOff, base + needleOff)` over a single buffer `buf` containing both strings. -/
@[expose] def strstrSameBufSpec (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + findStack
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 hayOff ∧ rb.x1 = base + BitVec.ofNat 64 needleOff ∧
      0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayOff + hay.length + 1 ≤ buf.length ∧ needleOff + needle.length + 1 ≤ buf.length ∧
      buf.extract hayOff (hayOff + hay.length + 1) = hay ++ [0#8] ∧
      buf.extract needleOff (needleOff + needle.length + 1) = needle ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr (base + BitVec.ofNat 64 hayOff) needle hay⌝ ∗
    ptsTo base dq buf

theorem memFindSretSpec_frameX16 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memFindSretSpec_frameX30 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memFindSretSameBufSpec_frameX16 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem memFindSretSameBufSpec_frameX30 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrPaddedSpec_frameX16 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrPaddedSpec_frameX30 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) :
    (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSpec_frameX16 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay needle : List (BitVec 8)) :
    (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSpec_frameX30 (findStack : Nat) (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay needle : List (BitVec 8)) :
    (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSameBufSpec_frameX16 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem strstrSameBufSpec_frameX30 (findStack : Nat) (base : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) (hayOff needleOff : Nat) (hay needle : List (BitVec 8)) :
    (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end

/-! ## Private helper lemmas -/

private theorem bv8_zext32_ne_zero_iff (b : BitVec 8) :
    (b.zeroExtend 32 != 0#32) = decide (b ≠ 0#8) := by
  by_cases h : b = 0#8
  · subst h; decide
  · have hne : b.zeroExtend 32 ≠ 0#32 := by
      intro heq
      apply h
      have h1 := congrArg (BitVec.truncate 8) heq
      simpa using h1
    simp [h, hne]

private theorem bv8_zext32_eq_iff (b c : BitVec 8) :
    (b.zeroExtend 32 != c.zeroExtend 32) = decide (b ≠ c) := by
  by_cases h : b = c
  · subst h; simp
  · have hne : b.zeroExtend 32 ≠ c.zeroExtend 32 := by
      intro heq
      apply h
      have h1 := congrArg (BitVec.truncate 8) heq
      simpa using h1
    simp [h, hne]

private theorem trunc32_and_ff_eq_zext (x : BitVec 64) :
    (x.truncate 32 &&& 0xff#32) = (x.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h : x.toNat % 2 ^ 32 &&& (2 ^ 8 - 1) = (x.toNat % 2 ^ 32) % 2 ^ 8 :=
    Nat.and_two_pow_sub_one_eq_mod (x.toNat % 2 ^ 32) 8
  have h255 : (255 % 2 ^ 32 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255, h]
  omega

private theorem decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [Val.decodeLE]

private theorem bv_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp [Nat.mod_eq_of_lt hlt] at h1
  omega

private theorem bv_ptr_sub1_add_succ (ptr : BitVec 64) (k : Nat) :
    (ptr - 1#64) + BitVec.ofNat 64 (k + 1) = ptr + BitVec.ofNat 64 k := by
  have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    rw [BitVec.ofNat_add]
  rw [h1]
  bv_omega

private theorem bv_ofNat_succ_sub1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
    rw [BitVec.ofNat_add]
  rw [h1]
  bv_omega

private theorem resolves_singleImmut {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (hnw : base.toNat + bs.length ≤ 2 ^ 64) (hlt : off < bs.length) :
    Resolves (MemState.ofSingleImmut base dq bs).origins
      (base + BitVec.ofNat 64 off) 1 ⟨0, off, 1⟩ :=
  ⟨rfl, ⟨.immut dq, ⟨base, bs.length⟩⟩, rfl, hnw, by dsimp; omega, rfl⟩

private theorem ctx_entails_emp (ctx : SepProp) : ctx ⊢ emp :=
  Entails.trans (Entails.of_eq (emp_sepConj ctx).symm) (sepConj_elim_left _ _)

private theorem readSlice_singleImmut_w8 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (hlt : off < bs.length) :
    (MemState.ofSingleImmut base dq bs).readSlice ⟨0, off, 1⟩ = [bs[off]'hlt] := by
  simp only [MemState.readSlice, MemState.ofSingleImmut]
  have hdrop : bs.drop off = bs[off]'hlt :: bs.drop (off + 1) :=
    List.drop_eq_getElem_cons hlt
  rw [hdrop]
  rfl

private theorem interpWorld_unit_singleImmut (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) ShallowState.unit
      { mem := MemState.ofSingleImmut base dq bs, user := () } = ptsTo base dq bs := by
  simp only [interpWorld, ShallowState.unit, ipm_atomsep_sepConj, ipm_atomsep_emp, sepConj_emp,
    interp_ofSingleImmut]

private theorem zext32_64_of_zext8_32 (c : BitVec 8) :
    (c.zeroExtend 32).zeroExtend 64 = c.zeroExtend 64 := by
  bv_omega

/-! ## `strrchr` V4 Shallow proof -/

private theorem strrchr_canonical_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strrchrCanonAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strrchrCanonAtom.id) ctx
      (strrchrPaddedSpec ptr dq s tail) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, symAddr := fun _ => 0#64 }
  have hVen : ctx ⊢ AtomVeneersLoaded strrchrCanonAtom pl :=
    Entails.trans (ctx_entails_emp ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := strrchr_lowerSound onExit pl ctx envCtx hCode hVen
  let bs : List (BitVec 8) := s ++ 0#8 :: tail
  have hbsLen : bs.length = s.length + 1 + tail.length := by
    simp [bs]; omega
  let st0 : MemState := MemState.ofSingleImmut ptr dq bs
  have hws0 : st0.WellSized := MemState.wellSized_ofSingleImmut ptr dq bs
  let callSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜∃ ch : BitVec 64, args = [.int .w64 ptr, .int .w64 ch] ∧
          0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
          ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
        ptsTo ptr dq bs
      post := fun args rets =>
        ⌜∃ ch : BitVec 64, args = [.int .w64 ptr, .int .w64 ch] ∧
          rets = [.int .w64 (strrchrPtr ptr (ch.truncate 8) s)]⌝ ∗
        ptsTo ptr dq bs }
  let rvWhole : RegionView := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5], exits := [] }
  let pre0 : List Val → List Val → WorldState Unit → Prop :=
    fun args0 args w =>
      ∃ ch : BitVec 64,
        args0 = [.int .w64 ptr, .int .w64 ch] ∧ args = args0 ∧
        0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
        ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64 ∧
        w = { mem := st0, user := () }
  have hCore : AbiCallOk onExit (pl.atomAddr strrchrCanonAtom.id) ctx
      (V4CallSpec.toAbiSpec strrchr_cc (strrchr_hints.frameSize + strrchr_hints.maxCalleeStack)
        callSpec) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args
      (stSpec := ShallowState.unit) (rv := rvWhole) (pre := pre0) (exitPost := fun _ _ _ _ => False)
      rfl rfl rfl hLower ?_ ?_
    · intro args
      refine pure_sepConj_elim_left fun ⟨ch, hArgs, hNoNul, hLenLt, hBound⟩ => ?_
      refine Entails.trans (Q := ⌜pre0 args args { mem := st0, user := () }⌝ ∗
          interpWorld ShallowState.unit { mem := st0, user := () }) ?_
        (sepExists_intro (Φ := fun w => ⌜pre0 args args w⌝ ∗ interpWorld ShallowState.unit w)
          { mem := st0, user := () })
      rw [interpWorld_unit_singleImmut]
      exact pure_sepConj_intro_left ⟨ch, hArgs, rfl, hNoNul, hLenLt, hBound, rfl⟩ (Entails.refl _)
    · intro args0 ab
      -- Block 5 (final return): args = [ptr, off, flag]
      let post5 : List Val → WorldState Unit → Prop :=
        fun args w =>
          ∃ ch : BitVec 64,
            args0 = [.int .w64 ptr, .int .w64 ch] ∧
            w = { mem := st0, user := () } ∧
            ∃ off flag : BitVec 64,
              args = [.int .w64 ptr, .int .w64 off, .int .w64 flag] ∧
              (if flag == 0#64 then 0#64 else ptr + off) = strrchrPtr ptr (ch.truncate 8) s
      let rv5 : RegionView := { entry := 5, bodyBlocks := [5], exits := [] }
      have hBlk5 : RegionLiftTerm arm64V4Arch .erased envCtx {} strrchr_l2 ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out)
          ShallowState.unit rv5 post5 (fun _ _ _ => False) := by
        refine regionLiftTerm_single_erased (by v4_reduce_l2_block) fun bArgs w F hPre _ => ?_
        rcases hPre with ⟨ch, hArgs0, rfl, off, flag, rfl, hRetEq⟩
        wp_erased_steps
        rw [interpWorld_unit_singleImmut]
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine pure_sepConj_intro_left ⟨ch, hArgs0, ?_⟩ (Entails.refl _)
        cases hEq : (flag == 0#64) <;> simp [hEq] at hRetEq ⊢ <;> exact hRetEq
      -- Loop 2 (Blocks 3 -> 4 -> 3 / 5): backward scan from `rem = s.length + 1` down to `0`
      let rvLoop2 : RegionView := { entry := 3, bodyBlocks := [3, 4], exits := [5] }
      let inv2 : List Val → WorldState Unit → Prop :=
        fun args w =>
          ∃ ch : BitVec 64, ∃ rem : Nat,
            args0 = [.int .w64 ptr, .int .w64 ch] ∧
            0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
            ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64 ∧
            rem ≤ s.length + 1 ∧
            (∀ j (hj : j < s.length), rem ≤ j → s[j]'hj ≠ ch.truncate 8) ∧
            (rem ≤ s.length → ch.truncate 8 ≠ 0#8) ∧
            args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 ((ch.truncate 8).zeroExtend 64), .int .w64 (ptr - 1#64)] ∧
            w = { mem := st0, user := () }
      let meas2 : List Val → WorldState Unit → Nat := fun args _ =>
        match args with
        | [_, .int .w64 remBv, _, _] => remBv.toNat
        | _ => 0
      have hLoop2 : RegionLiftTerm arm64V4Arch .erased envCtx {} strrchr_l2 ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out)
          ShallowState.unit rvLoop2 inv2 (fun b a w => b = 5 ∧ post5 a w) := by
        refine regionLiftTerm_loop inv2 meas2 (fun b a w => b = 5 ∧ post5 a w) fun m => ?_
        refine regionLiftTerm_single_erased
          (rv := { entry := 3, bodyBlocks := [3, 4], exits := [3, 5] })
          (by v4_reduce_l2_block) fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
        rcases hInv with ⟨ch, rem, hArgs0, hNoNul, hLenLt, hBound, hRemLe, hPostMiss, hZeroNe,
          rfl, rfl⟩
        have hRemLt64 : rem < 2 ^ 64 := by omega
        have hMeasEq : rem = m := by
          simpa [meas2, Nat.mod_eq_of_lt hRemLt64] using hMeas
        wp_erased_steps
        cases rem with
        | zero =>
          simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
          apply hExit 5 _ { mem := st0, user := () } (by simp)
          refine Or.inr ⟨by simp [rvLoop2], rfl, ch, hArgs0, rfl, 0#64, 0#64, by simp, ?_⟩
          have hcne : ch.truncate 8 ≠ 0#8 := hZeroNe (Nat.zero_le _)
          have hAllMiss : ∀ j (hj : j < s.length), s[j]'hj ≠ ch.truncate 8 :=
            fun j hj => hPostMiss j hj (Nat.zero_le _)
          simp [strrchrPtr, strrchrIdx_of_miss hcne hAllMiss]
        | succ k =>
          have hNe0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := bv_ofNat_ne_zero (by omega) hRemLt64
          have hFalse : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
            simp [hNe0]
          simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
          wp_erased_enter_l2
          wp_erased_steps
          have hkLtBs : k < bs.length := by omega
          have hNw : ptr.toNat + bs.length ≤ 2 ^ 64 := by omega
          have hRes : Resolves st0.origins ((ptr - 1#64) + BitVec.ofNat 64 (k + 1)) 1 ⟨0, k, 1⟩ := by
            rw [bv_ptr_sub1_add_succ]
            exact resolves_singleImmut hNw hkLtBs
          refine wpOps_load_world_erased (s := ⟨0, k, 1⟩) (o := ⟨.immut dq, ⟨ptr, bs.length⟩⟩)
            rfl (by simpa using hRes) hws0 ?_
          rw [readSlice_singleImmut_w8 hkLtBs, decodeLE_w8_singleton]
          wp_erased_steps
          have hTruncC : (((ch.truncate 8).zeroExtend 64).truncate 32) = (ch.truncate 8).zeroExtend 32 := by
            bv_omega
          by_cases hHit : bs[k]'hkLtBs = ch.truncate 8
          · have hCmpFalse : ((bs[k]'hkLtBs).zeroExtend 32 !=
                (((ch.truncate 8).zeroExtend 64).truncate 32)) = false := by
              rw [hTruncC, hHit]; simp
            simp only [hCmpFalse, Bool.false_eq_true, ↓reduceIte]
            apply hExit 5 _ { mem := st0, user := () } (by simp)
            refine Or.inr ⟨by simp [rvLoop2], rfl, ch, hArgs0, rfl,
              BitVec.ofNat 64 k, BitVec.ofNat 64 (k + 1), by simp [bv_ofNat_succ_sub1], ?_⟩
            rw [hFalse]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hkEq : k = s.length
            · subst hkEq
              have hByte0 : bs[s.length]'hkLtBs = 0#8 := by simp [bs]
              have hc0 : ch.truncate 8 = 0#8 := hHit.symm.trans hByte0
              rw [hc0, strrchrPtr_zero]
            · have hkLt : k < s.length := by omega
              have hByteS : bs[k]'hkLtBs = s[k]'hkLt := by
                simp [bs, List.getElem_append_left hkLt]
              have hHitS : s[k]'hkLt = ch.truncate 8 := hByteS.symm.trans hHit
              have hIdx := strrchrIdx_of_last_hit hNoNul hkLt hHitS
                (fun j hj hgt => hPostMiss j hj (by omega))
              simp [strrchrPtr, hIdx]
          · have hCmpTrue : ((bs[k]'hkLtBs).zeroExtend 32 !=
                (((ch.truncate 8).zeroExtend 64).truncate 32)) = true := by
              rw [hTruncC, bv8_zext32_eq_iff]; simp [hHit]
            simp only [hCmpTrue, ↓reduceIte]
            apply hExit 3 _ { mem := st0, user := () } (by simp)
            refine Or.inl ⟨rfl, ?_, ?_⟩
            · refine ⟨ch, k, hArgs0, hNoNul, hLenLt, hBound, by omega, ?_, ?_,
                by simp [bv_ofNat_succ_sub1], rfl⟩
              · intro j hj hle
                by_cases hjk : j = k
                · subst hjk
                  have hByteS : bs[j]'hkLtBs = s[j]'hj := by
                    simp [bs, List.getElem_append_left hj]
                  rw [← hByteS]; exact hHit
                · exact hPostMiss j hj (by omega)
              · intro hkle
                by_cases hkEq : k = s.length
                · subst hkEq
                  have hByte0 : bs[s.length]'hkLtBs = 0#8 := by simp [bs]
                  rw [hByte0] at hHit
                  exact Ne.symm hHit
                · exact hZeroNe (by omega)
            · have hkLt64 : k < 2 ^ 64 := by omega
              simp [meas2, bv_ofNat_succ_sub1, Nat.mod_eq_of_lt hkLt64, ← hMeasEq]
      -- Block 2 -> Loop 2 -> Block 5
      let pre2 : List Val → WorldState Unit → Prop :=
        fun args w =>
          ∃ ch : BitVec 64,
            args0 = [.int .w64 ptr, .int .w64 ch] ∧
            0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
            ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64 ∧
            args = [.int .w64 ptr, .int .w64 ch, .int .w64 (BitVec.ofNat 64 (s.length + 1))] ∧
            w = { mem := st0, user := () }
      let rv2 : RegionView := { entry := 2, bodyBlocks := [2], exits := [3] }
      have hBlk2 : RegionLiftTerm arm64V4Arch .erased envCtx {} strrchr_l2 ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out)
          ShallowState.unit rv2 pre2 (fun b a w => b = 3 ∧ inv2 a w) := by
        refine regionLiftTerm_single_erased (by v4_reduce_l2_block) fun bArgs w F hPre hExit => ?_
        rcases hPre with ⟨ch, hArgs0, hNoNul, hLenLt, hBound, rfl, rfl⟩
        wp_erased_steps
        apply hExit 3 _ { mem := st0, user := () } (by simp [rv2])
        refine ⟨rfl, ch, s.length + 1, hArgs0, hNoNul, hLenLt, hBound, Nat.le_refl _,
          fun j hj hge => by omega, fun hle => by omega, ?_, rfl⟩
        simp [trunc32_and_ff_eq_zext, zext32_64_of_zext8_32]
      have hFrom2 : RegionLiftTerm arm64V4Arch .erased envCtx {} strrchr_l2 ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out)
          ShallowState.unit { entry := 2, bodyBlocks := [2, 3, 4, 5], exits := [] } pre2
          (fun _ _ _ => False) := by
        refine regionLiftTerm_seq (rv₁ := rv2)
          (rvOut := { entry := 2, bodyBlocks := [2, 3, 4, 5], exits := [] })
          rfl hBlk2 fun b hb => ?_
        have hb3 : b = 3 := by simpa [rv2] using hb
        subst hb3
        refine regionLiftTerm_seq (rv₁ := rvLoop2)
          (rvOut := { entry := 3, bodyBlocks := [3, 4, 5], exits := [] })
          rfl (regionLiftTerm_weaken hLoop2 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h))
          fun b' hb' => ?_
        have hb5 : b' = 5 := by simpa [rvLoop2] using hb'
        subst hb5
        exact regionLiftTerm_weaken hBlk5 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h)
      -- Loop 1 (Block 1): forward NUL scan `i = 0 .. s.length`
      let rvLoop1 : RegionView := { entry := 1, bodyBlocks := [1], exits := [2] }
      let inv1 : List Val → WorldState Unit → Prop :=
        fun args w =>
          ∃ ch : BitVec 64, ∃ i : Nat,
            args0 = [.int .w64 ptr, .int .w64 ch] ∧
            0#8 ∉ s ∧ s.length + 1 < 2 ^ 64 ∧
            ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64 ∧
            i ≤ s.length ∧
            args = [.int .w64 ptr, .int .w64 ch, .int .w64 (BitVec.ofNat 64 i)] ∧
            w = { mem := st0, user := () }
      let meas1 : List Val → WorldState Unit → Nat := fun args _ =>
        match args with
        | [_, _, .int .w64 iBv] => s.length - iBv.toNat
        | _ => 0
      have hLoop1 : RegionLiftTerm arm64V4Arch .erased envCtx {} strrchr_l2 ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out)
          ShallowState.unit rvLoop1 inv1 (fun b a w => b = 2 ∧ pre2 a w) := by
        refine regionLiftTerm_loop inv1 meas1 (fun b a w => b = 2 ∧ pre2 a w) fun m => ?_
        refine regionLiftTerm_single_erased
          (rv := { entry := 1, bodyBlocks := [1], exits := [1, 2] })
          (by v4_reduce_l2_block) fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
        rcases hInv with ⟨ch, i, hArgs0, hNoNul, hLenLt, hBound, hiLe, rfl, rfl⟩
        have hiLt64 : i < 2 ^ 64 := by omega
        have hMeasEq : s.length - i = m := by
          simpa [meas1, Nat.mod_eq_of_lt hiLt64] using hMeas
        wp_erased_steps
        have hiLtBs : i < bs.length := by omega
        have hNw : ptr.toNat + bs.length ≤ 2 ^ 64 := by omega
        refine wpOps_load_world_erased (s := ⟨0, i, 1⟩) (o := ⟨.immut dq, ⟨ptr, bs.length⟩⟩)
          rfl (by simpa [evalCorePureOp, evalBinOp, Val.as64, Val.asInt] using resolves_singleImmut hNw hiLtBs) hws0 ?_
        rw [readSlice_singleImmut_w8 hiLtBs, decodeLE_w8_singleton]
        wp_erased_steps
        have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.ofNat_add]
        by_cases hiEq : i = s.length
        · subst hiEq
          have hByte0 : bs[s.length]'hiLtBs = 0#8 := by simp [bs]
          have hCmpFalse : ((bs[s.length]'hiLtBs).zeroExtend 32 != 0#32) = false := by
            rw [hByte0]; decide
          simp only [hCmpFalse, Bool.false_eq_true, ↓reduceIte]
          apply hExit 2 _ { mem := st0, user := () } (by simp)
          exact Or.inr ⟨by simp [rvLoop1], rfl, ch, hArgs0, hNoNul, hLenLt, hBound,
            by simp [hAdd1], rfl⟩
        · have hiLt : i < s.length := by omega
          have hByteS : bs[i]'hiLtBs = s[i]'hiLt := by
            simp [bs, List.getElem_append_left hiLt]
          have hNe0 : bs[i]'hiLtBs ≠ 0#8 := by
            rw [hByteS]
            intro h0
            exact hNoNul (h0 ▸ List.getElem_mem hiLt)
          have hCmpTrue : ((bs[i]'hiLtBs).zeroExtend 32 != 0#32) = true := by
            rw [bv8_zext32_ne_zero_iff]; simp [hNe0]
          simp only [hCmpTrue, ↓reduceIte]
          apply hExit 1 _ { mem := st0, user := () } (by simp)
          refine Or.inl ⟨rfl, ⟨ch, i + 1, hArgs0, hNoNul, hLenLt, hBound, by omega,
            by simp [hAdd1], rfl⟩, ?_⟩
          have hi1Lt64 : i + 1 < 2 ^ 64 := by omega
          simp [meas1, hAdd1, Nat.mod_eq_of_lt hi1Lt64]
          omega
      -- Block 0 -> Loop 1 -> Block 2..5
      let rv0 : RegionView := { entry := 0, bodyBlocks := [0], exits := [1] }
      have hBlk0 : RegionLiftTerm arm64V4Arch .erased envCtx {} strrchr_l2 ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out)
          ShallowState.unit rv0 (pre0 args0) (fun b a w => b = 1 ∧ inv1 a w) := by
        refine regionLiftTerm_single_erased (by v4_reduce_l2_block) fun bArgs w F hPre hExit => ?_
        rcases hPre with ⟨ch, hArgs0, rfl, hNoNul, hLenLt, hBound, rfl⟩
        subst hArgs0
        wp_erased_steps
        apply hExit 1 _ { mem := st0, user := () } (by simp [rv0])
        exact ⟨rfl, ch, 0, rfl, hNoNul, hLenLt, hBound, Nat.zero_le _, by simp, rfl⟩
      refine regionLiftTerm_seq (rv₁ := rv0) (rvOut := rvWhole) rfl hBlk0 fun b hb => ?_
      have hb1 : b = 1 := by simpa [rv0] using hb
      subst hb1
      refine regionLiftTerm_seq (rv₁ := rvLoop1)
        (rvOut := { entry := 1, bodyBlocks := [1, 2, 3, 4, 5], exits := [] })
        rfl (regionLiftTerm_weaken hLoop1 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h))
        fun b' hb' => ?_
      have hb2 : b' = 2 := by simpa [rvLoop1] using hb'
      subst hb2
      exact regionLiftTerm_weaken hFrom2 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h)
  -- Convert `V4CallSpec.toAbiSpec` to `strrchrPaddedSpec`
  refine AbiCallOk.conseq
    (by simp [V4CallSpec.toAbiSpec, strrchrPaddedSpec, strrchr_hints])
    (fun rb => ?_) (fun rb rb' => ?_) hCore
  · simp only [strrchrPaddedSpec, V4CallSpec.toAbiSpec, callSpec, readCallConvArgs, strrchr_cc,
      Arm64Loc.readMachineRegs, List.map]
    refine pure_sepConj_elim_left fun ⟨hx0, hNoNul, hLenLt, hBound⟩ => ?_
    refine pure_sepConj_intro_left ⟨rb.x1, ?_, hNoNul, hLenLt, hBound⟩ (Entails.refl _)
    simp [MachineRegs.readGpr, hx0]
  · simp only [strrchrPaddedSpec, V4CallSpec.toAbiSpec, callSpec, readCallConvArgs,
      readCallConvRets, strrchr_cc, Arm64Loc.readMachineRegs, List.map]
    refine pure_sepConj_elim_left fun ⟨ch, hArgs, hRets⟩ => ?_
    have hch : ch = rb.x1 := by
      have := congrArg (fun l => l[1]?) hArgs
      simpa [MachineRegs.readGpr] using this.symm
    have hret : rb'.x0 = strrchrPtr ptr (ch.truncate 8) s := by
      have := congrArg (fun l => l[0]?) hRets
      simpa [MachineRegs.readGpr] using this
    subst hch
    exact pure_sepConj_intro_left hret (Entails.refl _)

public section

theorem strrchr_padded_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac)
    (s tail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strrchrPaddedSpec ptr dq s tail) := by
  have hCode : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded strrchrCanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using
    strrchr_canonical_ok onExit (constAtomAddrPlacement atom.id pl)
      (CodeAtomLoaded atom pl) hCode ptr dq s tail

theorem strrchr_padded_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (id : AtomId) (ptr : BitVec 64) (dq : Dfrac)
    (s tail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strrchrAtomOf id) pl)
      (strrchrPaddedSpec ptr dq s tail) :=
  strrchr_padded_codeAtom_ok onExit (strrchrAtomOf id) pl ptr dq s tail
    (by simp [matchesNoRelocAtom, strrchrAtomOf, strrchrCanonAtom])

theorem strrchr_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrPaddedSpec ptr dq s tail) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_padded_codeAtom_ok onExit atom pl ptr dq s tail hMatch)

theorem strrchr_padded_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strrchrAtomOf id) pl)
    (ptr : BitVec 64) (dq : Dfrac) (s tail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrPaddedSpec ptr dq s tail) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_padded_atom_ok onExit pl id ptr dq s tail)

theorem strrchr_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) (strrchrSpec ptr dq s) := by
  refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
    (strrchr_padded_codeAtom_ok onExit atom pl ptr dq s [] hMatch)
  · exact Entails.refl _
  · exact Entails.refl _

theorem strrchr_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (id : AtomId) (ptr : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strrchrAtomOf id) pl)
      (strrchrSpec ptr dq s) :=
  strrchr_codeAtom_ok onExit (strrchrAtomOf id) pl ptr dq s
    (by simp [matchesNoRelocAtom, strrchrAtomOf, strrchrCanonAtom])

theorem strrchr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strrchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrSpec ptr dq s) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_codeAtom_ok onExit atom pl ptr dq s hMatch)

theorem strrchr_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strrchr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strrchrAtomOf id) pl)
    (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strrchr") ctx (strrchrSpec ptr dq s) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strrchr_atom_ok onExit pl id ptr dq s)

end

/-! ## `strstr` V4 Shallow proof -/

private theorem bv8_and1_zext32_ne_zero (b : BitVec 8) :
    ((b.zeroExtend 32 &&& 1#32) != 0#32) = ((b &&& 1#8) == 1#8) := by
  have hMod : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := by omega
  have hAnd1 : (b &&& 1#8).toNat = b.toNat % 2 := by
    simp [BitVec.toNat_and]
  have hAnd32 : (b.zeroExtend 32 &&& 1#32).toNat = b.toNat % 2 := by
    have hlt : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
    simp [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
  rcases hMod with h0 | h1
  · have hb8 : (b &&& 1#8) = 0#8 := BitVec.eq_of_toNat_eq (by rw [hAnd1, h0]; rfl)
    have hb32 : (b.zeroExtend 32 &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [hAnd32, h0]; rfl)
    rw [hb8, hb32]; decide
  · have hb8 : (b &&& 1#8) = 1#8 := BitVec.eq_of_toNat_eq (by rw [hAnd1, h1]; rfl)
    have hb32 : (b.zeroExtend 32 &&& 1#32) = 1#32 := BitVec.eq_of_toNat_eq (by rw [hAnd32, h1]; rfl)
    rw [hb8, hb32]; decide

private theorem resolves_origin_w8 {st : MemState} {oid : OriginId} {o : Origin}
    {baseOff idx : Nat}
    (hOrig : st.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap) (hBnd : baseOff + idx < o.ext.len) :
    Resolves st.origins ((o.ext.base + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 idx) 1
      ⟨oid, baseOff + idx, 1⟩ := by
  refine ⟨rfl, o, hOrig, hNw, by dsimp; omega, ?_⟩
  dsimp only
  rw [BitVec.ofNat_add]
  bv_omega

private theorem readSlice_origin_w8 {st : MemState} {oid : OriginId} {off : Nat} {b : BitVec 8}
    (hGet : (st.readOrigin oid)[off]? = some b) :
    st.readSlice ⟨oid, off, 1⟩ = [b] := by
  simp only [MemState.readOrigin] at hGet
  simp only [MemState.readSlice]
  have hlt : off < (st.bytes oid).length := by
    cases h : (st.bytes oid)[off]? with
    | none => rw [h] at hGet; cases hGet
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  have hval : (st.bytes oid)[off]'hlt = b := (List.getElem?_eq_some_iff.mp hGet).2
  have hdrop : (st.bytes oid).drop off =
      (st.bytes oid)[off]'hlt :: (st.bytes oid).drop (off + 1) :=
    List.drop_eq_getElem_cons hlt
  rw [hdrop, hval]
  rfl

private theorem readSlice_sret_found (idxVal : BitVec 64) (foundByte : BitVec 8)
    (pad7 : List (BitVec 8)) :
    AtomSep.Pure.readSlice (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) 8 1 = [foundByte] := by
  simp [AtomSep.Pure.readSlice, AsmCore.leBytes64]

private theorem readSlice_sret_idx (idxVal : BitVec 64) (foundByte : BitVec 8)
    (pad7 : List (BitVec 8)) :
    AtomSep.Pure.readSlice (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) 0 8 =
      AsmCore.leBytes64 idxVal := by
  simp [AtomSep.Pure.readSlice, AsmCore.leBytes64]

private theorem interpWorld_uninitBuf_eq (st : MemState) (addr : BitVec 64) (len : Nat) :
    interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) uninitBufState
      { mem := st, user := ⟨addr, len⟩ } = (interp st ∗ ptsToUninit addr len) := by
  simp only [interpWorld, uninitBufState, ipm_atomsep_sepConj]

private abbrev strstrCalleeCc : CallConv Arm64Loc := (strstr_ccEntries[1]'(by decide)).2

private theorem strstr_cc1_sig (findStack : Nat) :
    ∀ calleeCc, strstr_ccTable.lookup 1 = some calleeCc →
      callConvToCallSig? calleeCc findStack .sysv = some (CallSig.c 5 0 findStack .sysv) := by
  intro calleeCc hLookup
  have hEq : calleeCc = strstrCalleeCc := by
    simp only [strstr_ccTable, strstr_ccEntries] at hLookup
    exact Option.some.inj hLookup.symm
  subst hEq
  rfl

private theorem readCallConvArgs_strstrCalleeCc (rb : MachineRegs) :
    readCallConvArgs strstrCalleeCc rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl

private theorem readCallConvRets_strstrCalleeCc (rb : MachineRegs) :
    readCallConvRets strstrCalleeCc rb = [] := rfl

private theorem readCallConvArgs_strstr_cc (rb : MachineRegs) :
    readCallConvArgs strstr_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem readCallConvRets_strstr_cc (rb : MachineRegs) :
    readCallConvRets strstr_cc rb = [.int .w64 rb.x0] := rfl

private theorem strstr_l2_allocas : strstr_l2.allocas = [{ size := 16, align := 16 }] := rfl

private def mkStrstrFindV4Spec (st0 : MemState) (hayPtr needlePtr : BitVec 64)
    (hay needle : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜∃ sretPtr : BitVec 64,
      args = [.int .w64 sretPtr, .int .w64 hayPtr, .int .w64 (BitVec.ofNat 64 hay.length),
              .int .w64 needlePtr, .int .w64 (BitVec.ofNat 64 needle.length)] ∧
      sretPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    (match args with
     | .int .w64 sretPtr :: _ => ptsToUninit sretPtr 16
     | _ => ⌜False⌝) ∗
    interp st0
  post := fun args rets =>
    ⌜rets = []⌝ ∗
    (match args with
     | .int .w64 sretPtr :: _ =>
       ∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
         ⌜pad7.length = 7 ∧
           match findSubsliceIdx? needle hay with
           | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
           | none => (foundByte &&& 1#8) = 0#8⌝ ∗
         ptsTo sretPtr .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)
     | _ => ⌜False⌝) ∗
    interp st0

private theorem strstr_core_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (hay needle : List (BitVec 8))
    (st0 : MemState) (hws0 : st0.WellSized)
    (oidHay oidNeedle : OriginId) (oHay oNeedle : Origin)
    (hayOff needleOff : Nat)
    (hHayOrig : st0.origins[oidHay]? = some (some oHay))
    (hNeedleOrig : st0.origins[oidNeedle]? = some (some oNeedle))
    (hHayNw : oHay.ext.NoWrap) (hNeedleNw : oNeedle.ext.NoWrap)
    (hHayPtr : hayPtr = oHay.ext.base + BitVec.ofNat 64 hayOff)
    (hNeedlePtr : needlePtr = oNeedle.ext.base + BitVec.ofNat 64 needleOff)
    (hHayBnd : hayOff + hay.length + 1 ≤ oHay.ext.len)
    (hNeedleBnd : needleOff + needle.length + 1 ≤ oNeedle.ext.len)
    (hHayBytes : ∀ i (hi : i < hay.length),
      (st0.readOrigin oidHay)[hayOff + i]? = some (hay[i]'hi))
    (hHayNul : (st0.readOrigin oidHay)[hayOff + hay.length]? = some 0#8)
    (hNeedleBytes : ∀ j (hj : j < needle.length),
      (st0.readOrigin oidNeedle)[needleOff + j]? = some (needle[j]'hj))
    (hNeedleNul : (st0.readOrigin oidNeedle)[needleOff + needle.length]? = some 0#8)
    (hNoNulHay : 0#8 ∉ hay) (hNoNulNeedle : 0#8 ∉ needle)
    (hHayLt : hay.length + 1 < 2 ^ 64) (hNeedleLt : needle.length + 1 < 2 ^ 64)
    (hFindFnSpec : ctx ⊢ FnSpecAt onExit (pl.atomAddr memFindCanonId)
      (V4CallSpec.toCallSpec (CallSig.c 5 0 findStack .sysv)
        (mkStrstrFindV4Spec st0 hayPtr needlePtr hay needle))) :
    AbiCallOk onExit (pl.atomAddr strstrCanonAtom.id) ctx
      (V4CallSpec.toAbiSpec strstr_cc (48 + findStack)
        { cc := 0
          pre := fun args =>
            ⌜args = [.int .w64 hayPtr, .int .w64 needlePtr]⌝ ∗ interp st0
          post := fun _ rets =>
            ⌜rets = [.int .w64 (strstrPtr hayPtr needle hay)]⌝ ∗ interp st0 }) := by
  let findV4Spec := mkStrstrFindV4Spec st0 hayPtr needlePtr hay needle
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      callsInd := fun _ _ _ => False
      calls := fun sym ccId s => sym = 0 ∧ ccId = 1 ∧ s = findV4Spec }
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig)
      (spec : V4CallSpec SepProp),
      desc ∈ strstr_hints.callees →
      strstr_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc findStack desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec) := by
    intro desc calleeCc sig spec hMem hLookup hSig hCall
    have hDesc : desc =
        Arm64AtomCalleeDesc.mk 0 (.atom memFindCanonId 0) 0 1 0 .sysv [] := by
      simpa [strstr_hints] using hMem
    subst hDesc
    rcases hCall with ⟨_, _, rfl⟩
    have hSigEq : sig = CallSig.c 5 0 findStack .sysv := by
      have h1 := strstr_cc1_sig findStack calleeCc hLookup
      rw [h1] at hSig
      exact Option.some.inj hSig.symm
    subst hSigEq
    refine ⟨rfl, ?_⟩
    simpa [LinkPlacement.resolveTarget] using hFindFnSpec
  have hLower := strstr_lowerSoundWith onExit pl ctx envCtx findStack (fun _ => findStack)
    hCode hVen (fun _ _ => Nat.le_refl _) hCalls
  let callSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [.int .w64 hayPtr, .int .w64 needlePtr]⌝ ∗ interp st0
      post := fun _ rets =>
        ⌜rets = [.int .w64 (strstrPtr hayPtr needle hay)]⌝ ∗ interp st0 }
  let rvWhole : RegionView := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4], exits := [] }
  let pre0 : (AllocaId → BitVec 64) → List Val → List Val → WorldState UninitBuf → Prop :=
    fun ab args0 args w =>
      args0 = [.int .w64 hayPtr, .int .w64 needlePtr] ∧ args = args0 ∧
      (ab 0).toNat + 16 ≤ 2 ^ 64 ∧
      w = { mem := st0, user := ⟨ab 0, 16⟩ }
  refine abiCallOk_of_regionLiftTerm_noTpidrWith_args
    (stSpec := uninitBufState) (rv := rvWhole) (pre := pre0) (exitPost := fun _ _ _ _ _ => False)
    rfl rfl hLower ?_ ?_
  · intro args ab _
    rw [strstr_l2_allocas, allocaRes_singleton, sepConj_emp]
    dsimp only [callSpec]
    refine Entails.trans (Q := (⌜args = [.int .w64 hayPtr, .int .w64 needlePtr]⌝ ∗
        ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝) ∗ (interp st0 ∗ ptsToUninit (ab 0) 16))
      (by sep_perm) ?_
    rw [pure_sepConj_pure]
    refine pure_sepConj_elim_left fun ⟨hArgs, hAbNw⟩ => ?_
    refine Entails.trans (Q := ⌜pre0 ab args args { mem := st0, user := ⟨ab 0, 16⟩ }⌝ ∗
        interpWorld uninitBufState { mem := st0, user := ⟨ab 0, 16⟩ }) ?_
      (sepExists_intro
        (Φ := fun w => ⌜pre0 ab args args w⌝ ∗ interpWorld uninitBufState w)
        { mem := st0, user := ⟨ab 0, 16⟩ })
    rw [interpWorld_uninitBuf_eq]
    exact pure_sepConj_intro_left ⟨hArgs, rfl, hAbNw, rfl⟩ (Entails.refl _)
  · intro args0 ab _
    let retPost : List Val → SepProp := fun rets =>
      |==> (allocaRes strstr_l2.allocas ab ∗ callSpec.post args0 rets)
    -- Block 4: call `mem.find`, read sret `{idx, found}`, return pointer or 0
    let pre4 : List Val → WorldState UninitBuf → Prop :=
      fun args w =>
        (ab 0).toNat + 16 ≤ 2 ^ 64 ∧
        args = [.int .w64 needlePtr, .int .w64 hayPtr,
          .int .w64 (BitVec.ofNat 64 hay.length),
          .int .w64 (BitVec.ofNat 64 (needle.length + 1))] ∧
        w = { mem := st0, user := ⟨ab 0, 16⟩ }
    let rv4 : RegionView := { entry := 4, bodyBlocks := [4], exits := [] }
    have hBlk4 : RegionLiftTerm arm64V4Arch .erased envCtx {} strstr_l2 ab
        retPost retPost (fun out _ => onExit out) uninitBufState rv4 pre4
        (fun _ _ _ => False) := by
      refine regionLiftTerm_single_erased (by v4_reduce_l2_block) fun bArgs w F hPre _ => ?_
      rcases hPre with ⟨hAbNw, rfl, rfl⟩
      wp_erased_steps
      rw [interpWorld_uninitBuf_eq]
      -- Step `Op.call 0 1 [2, 0, 6, 8, 3]`
      have hCallEnv : envCtx.calls 0 1 findV4Spec := ⟨rfl, rfl, rfl⟩
      have hNeedleLenSub : BitVec.ofNat 64 (needle.length + 1) - 1#64 =
          BitVec.ofNat 64 needle.length := bv_ofNat_succ_sub1 needle.length
      refine Entails.trans (Q := findV4Spec.pre
          [.int .w64 (ab 0), .int .w64 hayPtr, .int .w64 (BitVec.ofNat 64 hay.length),
           .int .w64 needlePtr, .int .w64 (BitVec.ofNat 64 needle.length)] ∗ F) ?_ ?_
      · dsimp only [findV4Spec, mkStrstrFindV4Spec]
        refine Entails.trans (Q := (ptsToUninit (ab 0) 16 ∗ interp st0) ∗ F) (by sep_perm) ?_
        exact sepConj_mono (pure_sepConj_intro_left ⟨ab 0, rfl, hAbNw⟩ (Entails.refl _))
          (Entails.refl F)
      · have hArgsEq : envGetList
            [Val.int W.w64 (0#64 ||| hayPtr), Val.int W.w64 0#64, Val.int W.w64 (ab 0),
             Val.int W.w64 (BitVec.ofNat 64 (needle.length + 1) - 1#64), Val.int W.w64 1#64,
             Val.int W.w64 (BitVec.ofNat 64 (needle.length + 1)),
             Val.int W.w64 (BitVec.ofNat 64 hay.length),
             Val.int W.w64 hayPtr, Val.int W.w64 needlePtr] [2, 0, 6, 8, 3] =
            [.int .w64 (ab 0), .int .w64 hayPtr, .int .w64 (BitVec.ofNat 64 hay.length),
             .int .w64 needlePtr, .int .w64 (BitVec.ofNat 64 needle.length)] := by
          simp [envGetList, envGet, hNeedleLenSub]
        rw [← hArgsEq]
        refine ErasedSteps.wpOps_cons_call_erased envCtx {} ab (fun out _ => onExit out)
          0 1 [2, 0, 6, 8, 3] _ _ _ findV4Spec F hCallEnv fun retVals => ?_
        rw [hArgsEq]
        simp only [findV4Spec, mkStrstrFindV4Spec]
        refine Entails.trans (Q := ⌜retVals = []⌝ ∗
          ((∃ₛ (idxVal : BitVec 64) (foundByte : BitVec 8) (pad7 : List (BitVec 8)),
              ⌜pad7.length = 7 ∧
                match findSubsliceIdx? needle hay with
                | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
                | none => (foundByte &&& 1#8) = 0#8⌝ ∗
              ptsTo (ab 0) .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7)) ∗
            (interp st0 ∗ F))) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hRetsNil => ?_
        subst hRetsNil
        simp only [List.reverse_nil, List.nil_append]
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun idxVal => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun foundByte => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun pad7 => ?_
        refine Entails.trans (Q := ⌜pad7.length = 7 ∧
            match findSubsliceIdx? needle hay with
            | some idx => idxVal = BitVec.ofNat 64 idx ∧ (foundByte &&& 1#8) = 1#8
            | none => (foundByte &&& 1#8) = 0#8⌝ ∗
          (ptsTo (ab 0) .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) ∗
            (interp st0 ∗ F))) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hPad7, hFindPost⟩ => ?_
        have hSretLen : (AsmCore.leBytes64 idxVal ++ foundByte :: pad7).length = 16 := by
          simp [AsmCore.leBytes64, hPad7]
        -- Step `allocaAddr 0 8` + `load w8` (reads `foundByte`)
        wp_erased_pure
        refine ErasedSteps.wpOps_cons_load_ro_erased envCtx {} ab (fun out _ => onExit out)
          .w8 0 _ _ _ (interp st0 ∗ F) (ab 0) .full
          (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) 8 [foundByte]
          (by simp [envGet, Val.as64]) (by rw [hSretLen]; decide)
          (readSlice_sret_found idxVal foundByte pad7) ?_
        rw [val_decodeLE_w8]
        -- Step `allocaAddr 0 0` + `load w64` (reads `idxVal`)
        wp_erased_pure
        refine ErasedSteps.wpOps_cons_load_ro_erased envCtx {} ab (fun out _ => onExit out)
          .w64 0 _ _ _ (interp st0 ∗ F) (ab 0) .full
          (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) 0 (AsmCore.leBytes64 idxVal)
          (by simp [envGet, Val.as64]) (by rw [hSretLen]; decide)
          (readSlice_sret_idx idxVal foundByte pad7) ?_
        rw [val_decodeLE_w64]
        -- Step remaining pure ops + `Term.ret [0]`
        wp_erased_steps
        -- Show return value equals `strstrPtr hayPtr needle hay`
        have hRetEq : (if ((foundByte.zeroExtend 32 &&& 1#32) != 0#32) = true
            then hayPtr + idxVal else 0#64) = strstrPtr hayPtr needle hay := by
          rw [bv8_and1_zext32_ne_zero]
          cases hRes : findSubsliceIdx? needle hay with
          | none =>
            rw [hRes] at hFindPost
            simp [strstrPtr, hRes, hFindPost]
          | some idx =>
            rw [hRes] at hFindPost
            rcases hFindPost with ⟨rfl, hFound1⟩
            simp [strstrPtr, hRes, hFound1]
        -- Reclaim 16-byte alloca into `|==> (allocaRes strstr_l2.allocas ab ∗ callSpec.post args0 _)`
        refine Entails.trans (Q := ptsTo (ab 0) .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) ∗
            interp st0)
          (Entails.trans (by sep_perm) (sepConj_elim_left _ F)) ?_
        have hReclaim : ptsTo (ab 0) .full (AsmCore.leBytes64 idxVal ++ foundByte :: pad7) ⊢
            |==> ptsToUninit (ab 0) 16 :=
          AtomSep.IPM.ptsTo_reclaim_len (L := AtomSep.IPM.instIpmLogicAtomSep) 16 hSretLen
        refine Entails.trans (sepConj_mono hReclaim (Entails.refl _)) ?_
        refine Entails.trans (by rw [sepConj_comm]; exact bupd_frame_l _ _) ?_
        refine bupd_mono ?_
        dsimp only [retPost, callSpec]
        rw [strstr_l2_allocas, allocaRes_singleton, sepConj_emp]
        refine Entails.trans (Q := (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗
            (⌜_⌝ ∗ interp st0)) ?_ (Entails.refl _)
        refine Entails.trans (Q := ptsToUninit (ab 0) 16 ∗ interp st0) (by sep_perm) ?_
        refine sepConj_mono (pure_sepConj_intro_left hAbNw (Entails.refl _)) ?_
        refine pure_sepConj_intro_left ?_ (Entails.refl _)
        cases hCond : ((foundByte.zeroExtend 32 &&& 1#32) != 0#32) <;>
          simp [hCond] at hRetEq ⊢ <;> exact hRetEq
    -- Loop 2 (Block 3): scan `needle` for NUL
    let rvLoop2 : RegionView := { entry := 3, bodyBlocks := [3], exits := [4] }
    let inv2 : List Val → WorldState UninitBuf → Prop :=
      fun args w =>
        ∃ j : Nat,
          (ab 0).toNat + 16 ≤ 2 ^ 64 ∧ j ≤ needle.length ∧
          args = [.int .w64 needlePtr, .int .w64 hayPtr,
            .int .w64 (BitVec.ofNat 64 hay.length), .int .w64 (BitVec.ofNat 64 j)] ∧
          w = { mem := st0, user := ⟨ab 0, 16⟩ }
    let meas2 : List Val → WorldState UninitBuf → Nat := fun args _ =>
      match args with
      | [_, _, _, .int .w64 jBv] => needle.length - jBv.toNat
      | _ => 0
    have hLoop2 : RegionLiftTerm arm64V4Arch .erased envCtx {} strstr_l2 ab
        retPost retPost (fun out _ => onExit out) uninitBufState rvLoop2 inv2
        (fun b a w => b = 4 ∧ pre4 a w) := by
      refine regionLiftTerm_loop inv2 meas2 (fun b a w => b = 4 ∧ pre4 a w) fun m => ?_
      refine regionLiftTerm_single_erased
        (rv := { entry := 3, bodyBlocks := [3], exits := [3, 4] })
        (by v4_reduce_l2_block) fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
      rcases hInv with ⟨j, hAbNw, hjLe, rfl, rfl⟩
      have hjLt64 : j < 2 ^ 64 := by omega
      have hMeasEq : needle.length - j = m := by
        simpa [meas2, Nat.mod_eq_of_lt hjLt64] using hMeas
      wp_erased_steps
      have hRes : Resolves st0.origins (needlePtr + BitVec.ofNat 64 j) 1
          ⟨oidNeedle, needleOff + j, 1⟩ := by
        rw [hNeedlePtr]
        exact resolves_origin_w8 hNeedleOrig hNeedleNw (by omega)
      refine wpOps_load_world_erased (s := ⟨oidNeedle, needleOff + j, 1⟩) (o := oNeedle)
        hNeedleOrig (by simpa [evalCorePureOp, evalBinOp, Val.as64, Val.asInt] using hRes) hws0 ?_
      have hAdd1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.ofNat_add]
      by_cases hjEq : j = needle.length
      · subst hjEq
        rw [readSlice_origin_w8 hNeedleNul, val_decodeLE_w8]
        wp_erased_steps
        simp only [show ((0#8 : BitVec 8).zeroExtend 32 != 0#32) = false from by decide,
          Bool.false_eq_true, ↓reduceIte]
        apply hExit 4 _ { mem := st0, user := ⟨ab 0, 16⟩ } (by simp)
        exact Or.inr ⟨by simp [rvLoop2], rfl, hAbNw, by simp [hAdd1], rfl⟩
      · have hjLt : j < needle.length := by omega
        rw [readSlice_origin_w8 (hNeedleBytes j hjLt), val_decodeLE_w8]
        wp_erased_steps
        have hNe0 : needle[j]'hjLt ≠ 0#8 := fun h0 =>
          hNoNulNeedle (h0 ▸ List.getElem_mem hjLt)
        have hCmpTrue : ((needle[j]'hjLt).zeroExtend 32 != 0#32) = true := by
          rw [bv8_zext32_ne_zero_iff]; simp [hNe0]
        simp only [hCmpTrue, ↓reduceIte]
        apply hExit 3 _ { mem := st0, user := ⟨ab 0, 16⟩ } (by simp)
        refine Or.inl ⟨rfl, ⟨j + 1, hAbNw, by omega, by simp [hAdd1], rfl⟩, ?_⟩
        have hj1Lt64 : j + 1 < 2 ^ 64 := by omega
        simp [meas2, hAdd1, Nat.mod_eq_of_lt hj1Lt64]
        omega
    -- Block 2 -> Loop 2 -> Block 4
    let pre2 : List Val → WorldState UninitBuf → Prop :=
      fun args w =>
        (ab 0).toNat + 16 ≤ 2 ^ 64 ∧
        args = [.int .w64 needlePtr, .int .w64 (BitVec.ofNat 64 (hay.length + 1)),
          .int .w64 hayPtr] ∧
        w = { mem := st0, user := ⟨ab 0, 16⟩ }
    let rv2 : RegionView := { entry := 2, bodyBlocks := [2], exits := [3] }
    have hBlk2 : RegionLiftTerm arm64V4Arch .erased envCtx {} strstr_l2 ab
        retPost retPost (fun out _ => onExit out) uninitBufState rv2 pre2
        (fun b a w => b = 3 ∧ inv2 a w) := by
      refine regionLiftTerm_single_erased (by v4_reduce_l2_block) fun bArgs w F hPre hExit => ?_
      rcases hPre with ⟨hAbNw, rfl, rfl⟩
      wp_erased_steps
      apply hExit 3 _ { mem := st0, user := ⟨ab 0, 16⟩ } (by simp [rv2])
      exact ⟨rfl, 0, hAbNw, Nat.zero_le _, by simp [bv_ofNat_succ_sub1], rfl⟩
    have hFrom2 : RegionLiftTerm arm64V4Arch .erased envCtx {} strstr_l2 ab
        retPost retPost (fun out _ => onExit out) uninitBufState
        { entry := 2, bodyBlocks := [2, 3, 4], exits := [] } pre2 (fun _ _ _ => False) := by
      refine regionLiftTerm_seq (rv₁ := rv2)
        (rvOut := { entry := 2, bodyBlocks := [2, 3, 4], exits := [] }) rfl hBlk2 fun b hb => ?_
      have hb3 : b = 3 := by simpa [rv2] using hb
      subst hb3
      refine regionLiftTerm_seq (rv₁ := rvLoop2)
        (rvOut := { entry := 3, bodyBlocks := [3, 4], exits := [] })
        rfl (regionLiftTerm_weaken hLoop2 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h))
        fun b' hb' => ?_
      have hb4 : b' = 4 := by simpa [rvLoop2] using hb'
      subst hb4
      exact regionLiftTerm_weaken hBlk4 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h)
    -- Loop 1 (Block 1): scan `hay` for NUL
    let rvLoop1 : RegionView := { entry := 1, bodyBlocks := [1], exits := [2] }
    let inv1 : List Val → WorldState UninitBuf → Prop :=
      fun args w =>
        ∃ i : Nat,
          (ab 0).toNat + 16 ≤ 2 ^ 64 ∧ i ≤ hay.length ∧
          args = [.int .w64 needlePtr, .int .w64 (BitVec.ofNat 64 i), .int .w64 hayPtr] ∧
          w = { mem := st0, user := ⟨ab 0, 16⟩ }
    let meas1 : List Val → WorldState UninitBuf → Nat := fun args _ =>
      match args with
      | [_, .int .w64 iBv, _] => hay.length - iBv.toNat
      | _ => 0
    have hLoop1 : RegionLiftTerm arm64V4Arch .erased envCtx {} strstr_l2 ab
        retPost retPost (fun out _ => onExit out) uninitBufState rvLoop1 inv1
        (fun b a w => b = 2 ∧ pre2 a w) := by
      refine regionLiftTerm_loop inv1 meas1 (fun b a w => b = 2 ∧ pre2 a w) fun m => ?_
      refine regionLiftTerm_single_erased
        (rv := { entry := 1, bodyBlocks := [1], exits := [1, 2] })
        (by v4_reduce_l2_block) fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
      rcases hInv with ⟨i, hAbNw, hiLe, rfl, rfl⟩
      have hiLt64 : i < 2 ^ 64 := by omega
      have hMeasEq : hay.length - i = m := by
        simpa [meas1, Nat.mod_eq_of_lt hiLt64] using hMeas
      wp_erased_steps
      have hRes : Resolves st0.origins (hayPtr + BitVec.ofNat 64 i) 1
          ⟨oidHay, hayOff + i, 1⟩ := by
        rw [hHayPtr]
        exact resolves_origin_w8 hHayOrig hHayNw (by omega)
      refine wpOps_load_world_erased (s := ⟨oidHay, hayOff + i, 1⟩) (o := oHay)
        hHayOrig (by simpa [evalCorePureOp, evalBinOp, Val.as64, Val.asInt] using hRes) hws0 ?_
      have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.ofNat_add]
      by_cases hiEq : i = hay.length
      · subst hiEq
        rw [readSlice_origin_w8 hHayNul, val_decodeLE_w8]
        wp_erased_steps
        simp only [show ((0#8 : BitVec 8).zeroExtend 32 != 0#32) = false from by decide,
          Bool.false_eq_true, ↓reduceIte]
        apply hExit 2 _ { mem := st0, user := ⟨ab 0, 16⟩ } (by simp)
        exact Or.inr ⟨by simp [rvLoop1], rfl, hAbNw, by simp [hAdd1], rfl⟩
      · have hiLt : i < hay.length := by omega
        rw [readSlice_origin_w8 (hHayBytes i hiLt), val_decodeLE_w8]
        wp_erased_steps
        have hNe0 : hay[i]'hiLt ≠ 0#8 := fun h0 =>
          hNoNulHay (h0 ▸ List.getElem_mem hiLt)
        have hCmpTrue : ((hay[i]'hiLt).zeroExtend 32 != 0#32) = true := by
          rw [bv8_zext32_ne_zero_iff]; simp [hNe0]
        simp only [hCmpTrue, ↓reduceIte]
        apply hExit 1 _ { mem := st0, user := ⟨ab 0, 16⟩ } (by simp)
        refine Or.inl ⟨rfl, ⟨i + 1, hAbNw, by omega, by simp [hAdd1], rfl⟩, ?_⟩
        have hi1Lt64 : i + 1 < 2 ^ 64 := by omega
        simp [meas1, hAdd1, Nat.mod_eq_of_lt hi1Lt64]
        omega
    -- Block 0 -> Loop 1 -> Block 2..4
    let rv0 : RegionView := { entry := 0, bodyBlocks := [0], exits := [1] }
    have hBlk0 : RegionLiftTerm arm64V4Arch .erased envCtx {} strstr_l2 ab
        retPost retPost (fun out _ => onExit out) uninitBufState rv0 (pre0 ab args0)
        (fun b a w => b = 1 ∧ inv1 a w) := by
      refine regionLiftTerm_single_erased (by v4_reduce_l2_block) fun bArgs w F hPre hExit => ?_
      rcases hPre with ⟨hArgs0, rfl, hAbNw, rfl⟩
      subst hArgs0
      wp_erased_steps
      apply hExit 1 _ { mem := st0, user := ⟨ab 0, 16⟩ } (by simp [rv0])
      exact ⟨rfl, 0, hAbNw, Nat.zero_le _, by simp, rfl⟩
    refine regionLiftTerm_seq (rv₁ := rv0) (rvOut := rvWhole) rfl hBlk0 fun b hb => ?_
    have hb1 : b = 1 := by simpa [rv0] using hb
    subst hb1
    refine regionLiftTerm_seq (rv₁ := rvLoop1)
      (rvOut := { entry := 1, bodyBlocks := [1, 2, 3, 4], exits := [] })
      rfl (regionLiftTerm_weaken hLoop1 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h))
      fun b' hb' => ?_
    have hb2 : b' = 2 := by simpa [rvLoop1] using hb'
    subst hb2
    exact regionLiftTerm_weaken hFrom2 (fun _ _ ⟨_, h⟩ => h) (fun _ _ _ _ h => h)

private theorem strstrIdMap_self (strstrId findId : AtomId) :
    strstrIdMap strstrId findId strstrCanonAtom.id = strstrId := by
  simp [strstrIdMap]

private theorem strstrIdMap_find (strstrId findId : AtomId) :
    strstrIdMap strstrId findId memFindCanonId = findId := by
  simp [strstrIdMap, strstrCanonAtom, memFindCanonId]

private theorem matchesCodeAtomTemplate_strstrAtomOf (id findId : AtomId) :
    matchesCodeAtomTemplate (strstrIdMap id findId) strstrCanonAtom (strstrAtomOf id findId) = true := by
  simp [matchesCodeAtomTemplate, remapReloc, remapTargetRef, remapRelocTargetsInjective,
    strstrAtomOf, strstrCanonAtom, strstrIdMap, memFindCanonId]

private theorem atomVeneersLoaded_strstr_of_none {pl : LinkPlacement} {atom : CodeAtom}
    {findId : AtomId} (hven : pl.veneerAt atom.id 0x48 = none) :
    emp ⊢ AtomVeneersLoaded strstrCanonAtom (remapAtomPlacement (strstrIdMap atom.id findId) pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hrEq : r = { offset := 72, kind := .call26, target := .atom memFindCanonId 0, addend := 0 } := by
    simpa [strstrCanonAtom] using hr
  subst hrEq
  simpa [remapAtomPlacement, strstrIdMap_self] using hven

private theorem strstr_extract_elem_of_nul {buf s : List (BitVec 8)} {off : Nat}
    (_hBnd : off + s.length + 1 ≤ buf.length)
    (hExt : buf.extract off (off + s.length + 1) = s ++ [0#8]) :
    (∀ i (hi : i < s.length), buf[off + i]? = some (s[i]'hi)) ∧
    buf[off + s.length]? = some 0#8 := by
  have hAt : ∀ k (hk : k < s.length + 1),
      buf[off + k]? = some ((s ++ [0#8])[k]'(by simp; omega)) := by
    intro k hk
    have h1 : (buf.extract off (off + s.length + 1))[k]? = some ((s ++ [0#8])[k]'(by simp; omega)) := by
      rw [hExt, List.getElem?_eq_getElem (by simp; omega)]
    rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop] at h1
    exact h1
  refine ⟨fun i hi => ?_, ?_⟩
  · have := hAt i (by omega)
    simpa [List.getElem_append_left hi] using this
  · have := hAt s.length (by omega)
    simpa using this

private theorem strstr_extract_prefix {buf s : List (BitVec 8)} {off : Nat}
    (hExt : buf.extract off (off + s.length + 1) = s ++ [0#8]) :
    buf.extract off (off + s.length) = s := by
  have h1 := congrArg (List.take s.length) hExt
  simp only [List.extract_eq_take_drop] at h1 ⊢
  have hTakeL : (buf.drop off).take (off + s.length - off) =
      ((buf.drop off).take (off + s.length + 1 - off)).take s.length := by
    rw [List.take_take]
    congr 1
    omega
  rw [hTakeL, h1]
  simp

public section

theorem strstr_padded_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  by_cases hCond : 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64
  · rcases hCond with ⟨hNoNulHay, hNoNulNeedle, hHayLt, hNeedleLt, hHayBound, hNeedleBound⟩
    let idMap := strstrIdMap atom.id findId
    let pl' := remapAtomPlacement idMap pl
    have hCode' : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl' :=
      Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
    have hVen' : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl' :=
      Entails.trans (ctx_entails_emp ctx) (atomVeneersLoaded_strstr_of_none hven)
    let hayBs := hay ++ 0#8 :: hayTail
    let needleBs := needle ++ 0#8 :: needleTail
    let st0 := MemState.ofTwoImmut hayPtr dqHay hayBs needlePtr dqNeedle needleBs
    have hws0 : st0.WellSized := MemState.wellSized_ofTwoImmut hayPtr dqHay hayBs needlePtr dqNeedle needleBs
    have hHayLen : hayBs.length = hay.length + 1 + hayTail.length := by simp [hayBs]; omega
    have hNeedleLen : needleBs.length = needle.length + 1 + needleTail.length := by
      simp [needleBs]; omega
    have hFindFnSpec : ctx ⊢ FnSpecAt onExit (pl'.atomAddr memFindCanonId)
        (V4CallSpec.toCallSpec (CallSig.c 5 0 findStack .sysv)
          (mkStrstrFindV4Spec st0 hayPtr needlePtr hay needle)) := by
      have hAddr : pl'.atomAddr memFindCanonId = pl.atomAddr findId := by
        simp [pl', remapAtomPlacement, idMap, strstrIdMap_find]
      rw [hAddr]
      refine Bridges.fnSpecAt_of_abiCallOk_v4 (cc := strstrCalleeCc)
        (by rfl) (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hFind
      · rw [readCallConvArgs_strstrCalleeCc]
        dsimp only [mkStrstrFindV4Spec, memFindSretSpec]
        refine pure_sepConj_elim_left fun ⟨sretPtr, hArgs, hSretNw⟩ => ?_
        have h0 : rb.x0 = sretPtr := by
          have := congrArg (fun l => l[0]?) hArgs; simpa using this
        have h1 : rb.x1 = hayPtr := by
          have := congrArg (fun l => l[1]?) hArgs; simpa using this
        have h2 : rb.x2 = BitVec.ofNat 64 hay.length := by
          have := congrArg (fun l => l[2]?) hArgs; simpa using this
        have h3 : rb.x3 = needlePtr := by
          have := congrArg (fun l => l[3]?) hArgs; simpa using this
        have h4 : rb.x4 = BitVec.ofNat 64 needle.length := by
          have := congrArg (fun l => l[4]?) hArgs; simpa using this
        rw [interp_ofTwoImmut, h0]
        refine pure_sepConj_intro_left
          ⟨h1, h2, h3, h4, by omega, by omega, hSretNw, hHayBound, hNeedleBound⟩ ?_
        sep_perm
      · rw [readCallConvArgs_strstrCalleeCc, readCallConvRets_strstrCalleeCc]
        dsimp only [mkStrstrFindV4Spec, memFindSretSpec]
        rw [interp_ofTwoImmut]
        refine pure_sepConj_intro_left rfl ?_
        sep_perm
    have hCore := strstr_core_ok onExit pl' ctx hCode' hVen' findStack hayPtr needlePtr hay needle
      st0 hws0 0 1 ⟨.immut dqHay, ⟨hayPtr, hayBs.length⟩⟩ ⟨.immut dqNeedle, ⟨needlePtr, needleBs.length⟩⟩
      0 0 rfl rfl (by show hayPtr.toNat + hayBs.length ≤ 2 ^ 64; omega)
      (by show needlePtr.toNat + needleBs.length ≤ 2 ^ 64; omega)
      (by simp) (by simp) (by dsimp; omega) (by dsimp; omega)
      (fun i hi => by
        have hlt : i < hayBs.length := by omega
        simp [st0, MemState.readOrigin, MemState.ofTwoImmut, hayBs,
          List.getElem?_eq_getElem hlt, List.getElem_append_left hi])
      (by
        simp [st0, MemState.readOrigin, MemState.ofTwoImmut, hayBs])
      (fun j hj => by
        have hlt : j < needleBs.length := by omega
        simp [st0, MemState.readOrigin, MemState.ofTwoImmut, needleBs,
          List.getElem?_eq_getElem hlt, List.getElem_append_left hj])
      (by
        simp [st0, MemState.readOrigin, MemState.ofTwoImmut, needleBs])
      hNoNulHay hNoNulNeedle hHayLt hNeedleLt hFindFnSpec
    have hEntry : pl'.atomAddr strstrCanonAtom.id = pl.atomAddr atom.id := by
      simp [pl', remapAtomPlacement, idMap, strstrIdMap_self]
    rw [hEntry] at hCore
    refine AbiCallOk.conseq
      (by simp [V4CallSpec.toAbiSpec, strstrPaddedSpec])
      (fun rb => ?_) (fun rb rb' => ?_) hCore
    · dsimp only [strstrPaddedSpec, V4CallSpec.toAbiSpec]
      rw [readCallConvArgs_strstr_cc, interp_ofTwoImmut]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, _⟩ => ?_
      exact pure_sepConj_intro_left (by simp [hx0, hx1]) (Entails.refl _)
    · dsimp only [strstrPaddedSpec, V4CallSpec.toAbiSpec]
      rw [readCallConvRets_strstr_cc, interp_ofTwoImmut]
      refine pure_sepConj_elim_left fun hRets => ?_
      have hret : rb'.x0 = strstrPtr hayPtr needle hay := by
        have := congrArg (fun l => l[0]?) hRets; simpa using this
      exact pure_sepConj_intro_left hret (Entails.refl _)
  · intro rb cap hsp hcap
    refine Reaches.conseq (hpre := ?_)
      (hpost := fun _ => Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
      (Reaches.refl onExit (pl.atomAddr atom.id) ⌜False⌝)
    dsimp only [strstrPaddedSpec]
    refine Entails.trans (Q := ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧ 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
        hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
        hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
        needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝)
      (Entails.trans (by sep_perm) (sepConj_elim_left _ _)) ?_
    refine pure_elim fun ⟨_, _, h1, h2, h3, h4, h5, h6⟩ => ?_
    exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ hCond

theorem strstr_padded_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (id findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) :=
  strstr_padded_codeAtom_ok (strstrAtomOf id findId) findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail hFind
    (matchesCodeAtomTemplate_strstrAtomOf id findId)

theorem strstr_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  rw [hsym]
  exact strstr_padded_codeAtom_ok atom findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail hFind hMatch

theorem strstr_padded_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrPaddedSpec findStack hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  rw [hsym]
  exact strstr_padded_atom_ok id findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail hFind

theorem strstr_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle []))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) :=
  AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (strstr_padded_codeAtom_ok atom findId hcode hven findStack
      hayPtr needlePtr dqHay dqNeedle hay [] needle [] hFind hMatch)

theorem strstr_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (id findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle [])) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) :=
  strstr_codeAtom_ok (strstrAtomOf id findId) findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay needle hFind
    (matchesCodeAtomTemplate_strstrAtomOf id findId)

theorem strstr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle []))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) := by
  rw [hsym]
  exact strstr_codeAtom_ok atom findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay needle hFind hMatch

theorem strstr_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (findId : AtomId)
    (hsym : pl.symAddr "strstr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSpec findStack hayPtr needlePtr dqHay dqNeedle hay [] needle [])) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrSpec findStack hayPtr needlePtr dqHay dqNeedle hay needle) := by
  rw [hsym]
  exact strstr_atom_ok id findId hcode hven findStack
    hayPtr needlePtr dqHay dqNeedle hay needle hFind

theorem strstr_same_buf_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x48 = none)
    (findStack : Nat) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (hayOff needleOff : Nat) (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle))
    (hMatch : matchesCodeAtomTemplate (strstrIdMap atom.id findId) strstrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle) := by
  by_cases hCond : 0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
      hayOff + hay.length + 1 ≤ buf.length ∧ needleOff + needle.length + 1 ≤ buf.length ∧
      buf.extract hayOff (hayOff + hay.length + 1) = hay ++ [0#8] ∧
      buf.extract needleOff (needleOff + needle.length + 1) = needle ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64
  · rcases hCond with ⟨hNoNulHay, hNoNulNeedle, hHayLt, hNeedleLt, hHayBnd, hNeedleBnd,
      hHayExt, hNeedleExt, hBufNw⟩
    let idMap := strstrIdMap atom.id findId
    let pl' := remapAtomPlacement idMap pl
    have hCode' : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl' :=
      Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
    have hVen' : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl' :=
      Entails.trans (ctx_entails_emp ctx) (atomVeneersLoaded_strstr_of_none hven)
    let st0 := MemState.ofSingleImmut base dq buf
    have hws0 : st0.WellSized := MemState.wellSized_ofSingleImmut base dq buf
    have ⟨hHayBytes, hHayNul⟩ := strstr_extract_elem_of_nul hHayBnd hHayExt
    have ⟨hNeedleBytes, hNeedleNul⟩ := strstr_extract_elem_of_nul hNeedleBnd hNeedleExt
    have hHayPre : buf.extract hayOff (hayOff + hay.length) = hay := strstr_extract_prefix hHayExt
    have hNeedlePre : buf.extract needleOff (needleOff + needle.length) = needle :=
      strstr_extract_prefix hNeedleExt
    let hayPtr := base + BitVec.ofNat 64 hayOff
    let needlePtr := base + BitVec.ofNat 64 needleOff
    have hFindFnSpec : ctx ⊢ FnSpecAt onExit (pl'.atomAddr memFindCanonId)
        (V4CallSpec.toCallSpec (CallSig.c 5 0 findStack .sysv)
          (mkStrstrFindV4Spec st0 hayPtr needlePtr hay needle)) := by
      have hAddr : pl'.atomAddr memFindCanonId = pl.atomAddr findId := by
        simp [pl', remapAtomPlacement, idMap, strstrIdMap_find]
      rw [hAddr]
      refine Bridges.fnSpecAt_of_abiCallOk_v4 (cc := strstrCalleeCc)
        (by rfl) (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hFind
      · rw [readCallConvArgs_strstrCalleeCc]
        dsimp only [mkStrstrFindV4Spec, memFindSretSameBufSpec]
        refine pure_sepConj_elim_left fun ⟨sretPtr, hArgs, hSretNw⟩ => ?_
        have h0 : rb.x0 = sretPtr := by
          have := congrArg (fun l => l[0]?) hArgs; simpa using this
        have h1 : rb.x1 = hayPtr := by
          have := congrArg (fun l => l[1]?) hArgs; simpa using this
        have h2 : rb.x2 = BitVec.ofNat 64 hay.length := by
          have := congrArg (fun l => l[2]?) hArgs; simpa using this
        have h3 : rb.x3 = needlePtr := by
          have := congrArg (fun l => l[3]?) hArgs; simpa using this
        have h4 : rb.x4 = BitVec.ofNat 64 needle.length := by
          have := congrArg (fun l => l[4]?) hArgs; simpa using this
        rw [interp_ofSingleImmut, h0]
        refine pure_sepConj_intro_left
          ⟨h1, h2, h3, h4, by omega, by omega, hHayPre, hNeedlePre,
            by omega, by omega, hSretNw, hBufNw⟩ ?_
        sep_perm
      · rw [readCallConvArgs_strstrCalleeCc, readCallConvRets_strstrCalleeCc]
        dsimp only [mkStrstrFindV4Spec, memFindSretSameBufSpec]
        rw [interp_ofSingleImmut]
        refine pure_sepConj_intro_left rfl ?_
        sep_perm
    have hCore := strstr_core_ok onExit pl' ctx hCode' hVen' findStack hayPtr needlePtr hay needle
      st0 hws0 0 0 ⟨.immut dq, ⟨base, buf.length⟩⟩ ⟨.immut dq, ⟨base, buf.length⟩⟩
      hayOff needleOff rfl rfl hBufNw hBufNw rfl rfl hHayBnd hNeedleBnd
      hHayBytes hHayNul hNeedleBytes hNeedleNul
      hNoNulHay hNoNulNeedle hHayLt hNeedleLt hFindFnSpec
    have hEntry : pl'.atomAddr strstrCanonAtom.id = pl.atomAddr atom.id := by
      simp [pl', remapAtomPlacement, idMap, strstrIdMap_self]
    rw [hEntry] at hCore
    refine AbiCallOk.conseq
      (by simp [V4CallSpec.toAbiSpec, strstrSameBufSpec])
      (fun rb => ?_) (fun rb rb' => ?_) hCore
    · dsimp only [strstrSameBufSpec, V4CallSpec.toAbiSpec]
      rw [readCallConvArgs_strstr_cc, interp_ofSingleImmut]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, _⟩ => ?_
      exact pure_sepConj_intro_left (by simp [hx0, hx1, hayPtr, needlePtr]) (Entails.refl _)
    · dsimp only [strstrSameBufSpec, V4CallSpec.toAbiSpec]
      rw [readCallConvRets_strstr_cc, interp_ofSingleImmut]
      refine pure_sepConj_elim_left fun hRets => ?_
      have hret : rb'.x0 = strstrPtr hayPtr needle hay := by
        have := congrArg (fun l => l[0]?) hRets; simpa using this
      exact pure_sepConj_intro_left hret (Entails.refl _)
  · intro rb cap hsp hcap
    refine Reaches.conseq (hpre := ?_)
      (hpost := fun _ => Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
      (Reaches.refl onExit (pl.atomAddr atom.id) ⌜False⌝)
    dsimp only [strstrSameBufSpec]
    refine Entails.trans (Q := ⌜rb.x0 = base + BitVec.ofNat 64 hayOff ∧
        rb.x1 = base + BitVec.ofNat 64 needleOff ∧
        0#8 ∉ hay ∧ 0#8 ∉ needle ∧
        hay.length + 1 < 2 ^ 64 ∧ needle.length + 1 < 2 ^ 64 ∧
        hayOff + hay.length + 1 ≤ buf.length ∧ needleOff + needle.length + 1 ≤ buf.length ∧
        buf.extract hayOff (hayOff + hay.length + 1) = hay ++ [0#8] ∧
        buf.extract needleOff (needleOff + needle.length + 1) = needle ++ [0#8] ∧
        base.toNat + buf.length ≤ 2 ^ 64⌝)
      (Entails.trans (by sep_perm) (sepConj_elim_left _ _)) ?_
    refine pure_elim fun ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
    exact absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hCond

theorem strstr_same_buf_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (id findId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strstrAtomOf id findId) pl)
    (hven : pl.veneerAt id 0x48 = none)
    (findStack : Nat) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (hayOff needleOff : Nat) (hay needle : List (BitVec 8))
    (hFind : AbiCallOk onExit (pl.atomAddr findId) ctx
      (memFindSretSameBufSpec findStack base dq buf hayOff needleOff hay needle)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strstrSameBufSpec findStack base dq buf hayOff needleOff hay needle) :=
  strstr_same_buf_codeAtom_ok (strstrAtomOf id findId) findId hcode hven findStack
    base dq buf hayOff needleOff hay needle hFind
    (matchesCodeAtomTemplate_strstrAtomOf id findId)

end

end VerifiedLibraries.Musl
