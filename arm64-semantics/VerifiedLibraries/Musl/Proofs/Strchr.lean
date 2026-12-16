/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Strchr
public import VerifiedLibraries.Musl.Proofs.StrchrAtoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrchrV4
import VerifiedLibraries.Musl.Generated.StrchrnulV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# ProofLib V4 Shallow `strchr` & `__strchrnul` Proofs (`VerifiedLibraries.Musl.Proofs.Strchr`)

Layout-generic, arbitrary-`CodeAtom` `ProofLib.V4.Shallow` (`NoTpidr`, `Origins`, `RegionLiftTerm`,
`CallSummary`, `V4CallSpec.ofShallowSummaryAt`) proofs for stock musl 1.2.5:
1. `__strchrnul` (`strchrnulCanonAtom`, 42 insns, 1 reloc `CALL26 strlen`):
   - Non-zero path (`ch ≠ 0#8`, `stackNeed := 32`, dead `strlen` veneer stripped — zero `strlen`
     or veneer hypotheses needed): unaligned prologue → 8-byte SWAR loop → byte tail loop.
   - General path (all `ch : BitVec 8`, `stackNeed := 32 + strlenStack`): composes any `strlen`
     contract on `ch = 0#8`.
2. `strchr` (`strchrCanonAtom`, 11 insns, 1 reloc `CALL26 __strchrnul`):
   - Compositional proof (`stackNeed := 32 + calleeStack`) from any `__strchrnul` contract.
   - End-to-end non-zero (`stackNeed := 64`) and general (`stackNeed := 64 + strlenStack`) proofs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.StrchrV4
open VerifiedLibraries.Musl.Generated.StrchrnulV4

/-! ## 1. Shared Shallow-Origin, Bitvector, Buffer & Dead-Veneer Helpers -/

private theorem bv64_add_ofNat_add (base : BitVec 64) (idx k : Nat) :
    base + BitVec.ofNat 64 idx + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (idx + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptr_add_sub_toNat (ptr : BitVec 64) {idx : Nat} (hlt : idx < 2 ^ 64) :
    ((ptr + BitVec.ofNat 64 idx) - ptr).toNat = idx := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem trunc32_and_255_eq (x1 : BitVec 64) :
    (x1.truncate 32 &&& 0xff#32) = (x1.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hff : (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 := by decide
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, hff,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem trunc32_and_255_zext64 (x1 : BitVec 64) :
    (x1.truncate 32 &&& 0xff#32).zeroExtend 64 = (x1.truncate 8).zeroExtend 64 := by
  rw [trunc32_and_255_eq]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem zext64_byte_trunc32 (c : BitVec 8) :
    (c.zeroExtend 64).truncate 32 = c.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem trunc8_zext64_trunc32 (x1 : BitVec 64) :
    ((x1.truncate 32).zeroExtend 64).truncate 8 = x1.truncate 8 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem sxtw_zext64_byte (c : BitVec 8) :
    (c.zeroExtend 64 <<< 32).sshiftRight 32 = c.zeroExtend 64 :=
  (by decide : ∀ x : BitVec 8, (x.zeroExtend 64 <<< 32).sshiftRight 32 = x.zeroExtend 64) c

private theorem sub_zext32_eq_zero_iff (b c : BitVec 8) :
    ((b.zeroExtend 32 - c.zeroExtend 32) == 0#32) = (b == c) := by
  by_cases h : b = c
  · subst h; simp
  · have hne : b.zeroExtend 32 - c.zeroExtend 32 ≠ 0#32 := fun heq => by
      have hadd := congrArg (· + c.zeroExtend 32) heq
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at hadd
      exact h ((zext32_eq_iff b c).mp hadd)
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem bvInsertBits_negOnes64 :
    ProofLib.V4.bvInsertBits 0 16 (0#64 ||| 0xfefefefefefefefe#64) 0xfeff#64 = muslNegOnes64 := by
  decide

private theorem aligned_mod8_iff (base : BitVec 64) {idx : Nat}
    (hbnd : base.toNat + idx < 2 ^ 64) :
    (((base + BitVec.ofNat 64 idx) &&& 7#64) == 0#64) = true ↔ (base.toNat + idx) % 8 = 0 := by
  rw [beq_iff_eq]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := by decide
  have hAnd : ((base + BitVec.ofNat 64 idx) &&& 7#64).toNat = (base.toNat + idx) % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt hbnd, h7,
      Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨fun h => by rw [← hAnd, h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [hAnd, h]; rfl)⟩

private theorem swar_mask_eq (w k : BitVec 64) :
    ((((w + muslNegOnes64) &&& ~~~w) ||| (((w ^^^ k) + muslNegOnes64) &&& ~~~(w ^^^ k))) &&&
      muslHighs64) = muslHasZero64 w ||| muslHasZero64 (w ^^^ k) := by
  unfold muslHasZero64; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]; exact Bool.and_or_distrib_right _ _ _

private theorem buf_get_nul (bs pad : List (BitVec 8)) (h : bs.length < (bs ++ [0#8] ++ pad).length) :
    (bs ++ [0#8] ++ pad)[bs.length]'h = 0#8 := by
  simp only [List.append_assoc]; rw [List.getElem_append_right (Nat.le_refl _)]; simp

private theorem buf_get_lt {bs pad : List (BitVec 8)} {idx : Nat} (hlt : idx < bs.length)
    (h : idx < (bs ++ [0#8] ++ pad).length) :
    (bs ++ [0#8] ++ pad)[idx]'h = bs[idx]'hlt := by
  simp only [List.append_assoc]; exact List.getElem_append_left hlt

private theorem miss_step {bs : List (BitVec 8)} {ch : BitVec 8} {idx : Nat} (hlt : idx < bs.length)
    (hmiss : ∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) (hne : bs[idx]'hlt ≠ ch) :
    ∀ j (hj : j < bs.length), j < idx + 1 → bs[j]'hj ≠ ch := fun j hj hlt' => by
  by_cases hji : j < idx
  · exact hmiss j hj hji
  · exact (show j = idx by omega) ▸ hne

private theorem ret_unit_world {w : WorldState Unit} {st : MemState} {F Q : SepProp}
    (hwm : w.mem = st) (h : interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢ Q) :
    (interpWorld (L := arm64V4Arch.logic)
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢ Q := by
  refine Entails.trans (sepConj_elim_left _ F) ?_
  rw [show interpWorld (L := arm64V4Arch.logic)
        (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w =
        interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem from
      interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep) w, hwm]
  exact h

private theorem wpOps_load_byte_single {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState Unit} {base : BitVec 64} {dq : Dfrac} {buf : Bytes} {off : Nat} {F : SepProp}
    (hwm : w.mem = MemState.ofSingleImmut base dq buf)
    (hbnd : base.toNat + buf.length ≤ 2 ^ 64) (hlt : off < buf.length)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hCont : (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (buf[off]'hlt) :: env) k) :
    (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_world_erased (s := ⟨0, off, 1⟩) (by rw [hwm]; rfl)
    (by rw [hwm, hAddr]; exact ⟨rfl, ⟨.immut dq, ⟨base, buf.length⟩⟩, rfl, hbnd,
          Nat.succ_le_of_lt hlt, rfl⟩)
    (by rw [hwm]; exact MemState.wellSized_ofSingleImmut base dq buf) ?_
  rw [show w.mem.readSlice ⟨0, off, 1⟩ = [buf[off]'hlt] by
        rw [hwm]; exact readSlice_one_eq_singleton hlt, val_decodeLE_w8]
  exact hCont

private theorem wpOps_load_word64_single {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState Unit} {base : BitVec 64} {dq : Dfrac} {buf : Bytes} {off : Nat} {F : SepProp}
    (hwm : w.mem = MemState.ofSingleImmut base dq buf)
    (hbnd : base.toNat + buf.length ≤ 2 ^ 64) (hle : off + 8 ≤ buf.length)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hCont : (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (Arm64.word64OfBytesLE buf off) :: env) k) :
    (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_world_erased (s := ⟨0, off, 8⟩) (by rw [hwm]; rfl)
    (by rw [hwm, hAddr]; exact ⟨rfl, ⟨.immut dq, ⟨base, buf.length⟩⟩, rfl, hbnd, hle, rfl⟩)
    (by rw [hwm]; exact MemState.wellSized_ofSingleImmut base dq buf) ?_
  rw [show w.mem.readSlice ⟨0, off, 8⟩ = Arm64.leBytes64 (Arm64.word64OfBytesLE buf off) by
        rw [hwm, AtomSep.Pure.leBytes64_word64OfBytesLE hle]; rfl, val_decodeLE_w64]
  exact hCont

private theorem matches_strchrAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) strchrCanonAtom (strchrAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, strchrCanonAtom, strchrAtomOf, remapReloc, remapTargetRef,
    remapRelocTargetsInjective]

private theorem matches_strchrnulAtomOf (id : AtomId) :
    matchesCodeAtomTemplate (fun _ => id) strchrnulCanonAtom (strchrnulAtomOf id) = true := by
  simp [matchesCodeAtomTemplate, strchrnulCanonAtom, strchrnulAtomOf, remapReloc, remapTargetRef,
    remapRelocTargetsInjective]

/-- Auxiliary placement folding any veneer at dead offset `0x18` (`bl strlen`, unreachable when
    `ch ≠ 0#8`) into `symAddr "strlen"`, discharging `AtomVeneersLoaded` from `emp`. -/
private def stripStrchrnulVeneer (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun _ _ => none
    symAddr := fun name =>
      if name == "strlen" then (pl.veneerAt strchrnulCanonAtom.id 24).getD (pl.symAddr name)
      else pl.symAddr name }

private theorem relocSiteAt_strchrnulCanon (off : Nat) (r : RelocSite)
    (h : relocSiteAt strchrnulCanonAtom.relocs off = some r) :
    off = 24 ∧ r = { offset := 24, kind := .call26, target := .sym "strlen" false, addend := 0 } := by
  unfold relocSiteAt at h; dsimp only [strchrnulCanonAtom, List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hEq; exact ⟨(by simpa using hEq : (24 : Nat) = off).symm, (Option.some.inj h).symm⟩
  · cases h

private theorem singleRelocRealizesWord_stripStrchrnulVeneer
    (pl : LinkPlacement) (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r : RelocSite)
    (h : relocSiteAt strchrnulCanonAtom.relocs off = some r) :
    singleRelocRealizesWord strchrnulCanonAtom.id (stripStrchrnulVeneer pl) pc off w0 wElf r =
    singleRelocRealizesWord strchrnulCanonAtom.id pl pc off w0 wElf r := by
  obtain ⟨rfl, rfl⟩ := relocSiteAt_strchrnulCanon off r h
  simp [singleRelocRealizesWord, stripStrchrnulVeneer, LinkPlacement.isUndefWeakTarget,
    LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem codeAtomRealizesWords_stripStrchrnulVeneer (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords strchrnulCanonAtom (stripStrchrnulVeneer pl) base n off atomRest sliceRest =
      codeAtomRealizesWords strchrnulCanonAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, _, _ => by
    unfold codeAtomRealizesWords
    cases h : relocSiteAt strchrnulCanonAtom.relocs off with
    | none => rfl | some r => exact singleRelocRealizesWord_stripStrchrnulVeneer pl _ off _ _ r h
  | k + 2, off, atomRest, sliceRest => by
    unfold codeAtomRealizesWords
    have hNone : relaxableAdrpAddAt strchrnulCanonAtom off = none ∧
        relaxableGotPairAt strchrnulCanonAtom off = none ∧
        relaxableTlsIePairAt strchrnulCanonAtom off = none := by
      unfold relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
      cases h : relocSiteAt strchrnulCanonAtom.relocs off with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some r => obtain ⟨_, rfl⟩ := relocSiteAt_strchrnulCanon off r h; exact ⟨rfl, rfl, rfl⟩
    rw [hNone.1, hNone.2.1, hNone.2.2]; dsimp only []
    have hRec := codeAtomRealizesWords_stripStrchrnulVeneer pl base (k + 1) (off + 4)
      (atomRest.drop 4) (sliceRest.drop 4)
    cases h : relocSiteAt strchrnulCanonAtom.relocs off with
    | none => dsimp only []; rw [hRec]
    | some r => dsimp only []; rw [singleRelocRealizesWord_stripStrchrnulVeneer pl _ off _ _ r h, hRec]

private theorem codeAtomLoaded_stripStrchrnulVeneer (pl : LinkPlacement) :
    CodeAtomLoaded strchrnulCanonAtom pl ⊢
      CodeAtomLoaded strchrnulCanonAtom (stripStrchrnulVeneer pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => Entails.trans ?_ (sepExists_intro _ slice)
  have hReal : codeAtomRealizesSlice strchrnulCanonAtom (stripStrchrnulVeneer pl) slice =
      codeAtomRealizesSlice strchrnulCanonAtom pl slice := by
    unfold codeAtomRealizesSlice
    change (_ && codeAtomRealizesWords strchrnulCanonAtom (stripStrchrnulVeneer pl)
      (pl.atomAddr strchrnulCanonAtom.id) (strchrnulCanonAtom.bytes.length / 4) 0
      strchrnulCanonAtom.bytes slice) = _
    rw [codeAtomRealizesWords_stripStrchrnulVeneer]; rfl
  rw [hReal]; exact Entails.refl _

/-! ## 2. Public `AbiSpec` Contracts -/

public section

/-- Parametric padded `strlen(ptr)` contract accepted by `__strchrnul` / `strchr` on `ch = 0#8`
    (definitionally equal to `strlenPaddedSpec` when `stackNeed := 16`). -/
@[expose] def strchrStrlenSpec (ptr : BitVec 64) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (stackNeed : Nat := 16) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strchrStrlenSpec

/-- Padded `__strchrnul(ptr, ch)` contract over `ptsTo ptr dq (bs ++ [0#8] ++ pad)`.
    `alignedTailOk ptr (bs.length + 1) pad.length` holds whenever `7 ≤ pad.length` or when the
    buffer ends on an 8-byte boundary (e.g. `pad = []` at an 8-byte aligned end). -/
@[expose] def strchrnulPaddedSpec (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.truncate 8 = ch ∧ 0#8 ∉ bs ∧
      ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
      alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = strchrnulPtr ptr ch bs⌝ ∗ ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strchrnulPaddedSpec

/-- Padded `strchr(ptr, ch)` contract over `ptsTo ptr dq (bs ++ [0#8] ++ pad)`. -/
@[expose] def strchrPaddedSpec (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (stackNeed : Nat := 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.truncate 8 = ch ∧ 0#8 ∉ bs ∧
      ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
      alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = strchrPtr ptr ch bs⌝ ∗ ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strchrPaddedSpec

end

/-! ## 3. Shared V4 Call & Precondition Helpers -/

private def strchrFamilyV4Spec (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (res : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1] =>
        ⌜x0 = ptr ∧ x1.truncate 8 = ch ∧ 0#8 ∉ bs ∧
          ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
          alignedTailOk ptr (bs.length + 1) pad.length⌝ ∗
        ptsTo ptr dq (bs ++ [0#8] ++ pad)
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] => ⌜ret = res⌝ ∗ ptsTo ptr dq (bs ++ [0#8] ++ pad)
    | _ => ⌜False⌝

private def paddedEntryPre (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) : List Val → WorldState Unit → Prop := fun args w =>
  w.mem = MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad) ∧ 0#8 ∉ bs ∧
    ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
    alignedTailOk ptr (bs.length + 1) pad.length ∧
    ∃ x1 : BitVec 64, x1.truncate 8 = ch ∧ args = [.int .w64 ptr, .int .w64 x1]

private theorem paddedV4Pre_entails (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (res : BitVec 64) (args : List Val) :
    (strchrFamilyV4Spec ptr ch dq bs pad res).pre args ⊢
      ∃ₛ w : WorldState Unit, ⌜paddedEntryPre ptr ch dq bs pad args w⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep)
          (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w := by
  dsimp only [strchrFamilyV4Spec]; split
  · rename_i x0 x1
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnn, hbnd, hTail⟩ => ?_
    subst x0
    refine Entails.trans ?_
      (sepExists_intro _ (⟨MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad), ()⟩ : WorldState Unit))
    refine pure_sepConj_intro_left ⟨rfl, hnn, hbnd, hTail, x1, hx1, rfl⟩ ?_
    rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleImmut]
    exact Entails.refl _
  · exact pure_elim False.elim

private theorem roSummary_post_entails {ptr : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    {ccId : CallConvId} {S : CallSummary Arm64.RegWidth} {args rets : List Val}
    (hParams : S.params = []) (hCons : S.consumed = [])
    {retV expectV : BitVec 64}
    (hPost : retV = expectV → S.post args [] [] rets [] []) :
    (⌜retV = expectV⌝ ∗ ptsTo ptr dq buf) ⊢
      (V4CallSpec.ofShallowSummaryAt ccId S (MemState.ofSingleImmut ptr dq buf) []).post
        args rets := by
  dsimp only [V4CallSpec.ofShallowSummaryAt]
  refine pure_sepConj_elim_left fun hRet => ?_
  refine Entails.trans ?_ (sepExists_intro _ [])
  refine Entails.trans ?_ (sepExists_intro _ [])
  refine pure_sepConj_intro_left (hPost hRet) ?_
  dsimp only [MemState.applyCall, MemState.applyWrites, MemState.applyConsumed, MemState.applyFresh]
  rw [hParams, hCons]; dsimp only [MemState.applyWrites, MemState.applyConsumed]
  rw [interp_ofSingleImmut]; exact Entails.refl _

/-! ## 4. `__strchrnul` Proofs (Non-Zero SWAR & Full `ch`) -/

private def strlenSummary (ptr : BitVec 64) (bs pad : List (BitVec 8)) :
    CallSummary Arm64.RegWidth where
  params := []; consumed := []
  pre := fun args _ _ =>
    args = [.int .w64 ptr] ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64
  post := fun _ _ _ rets outs fresh =>
    outs = [] ∧ fresh = [] ∧ rets = [.int .w64 (BitVec.ofNat 64 bs.length)]

private def strchrnulScanCond (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) : List Val → WorldState Unit → Prop := fun largs w =>
  w.mem = MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad) ∧ ∃ idx : Nat, idx ≤ bs.length ∧
    (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) ∧
    largs = [.int .w64 (ch.zeroExtend 64), .int .w64 (ptr + BitVec.ofNat 64 idx)]

private def strchrnulAlignedCond (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) : List Val → WorldState Unit → Prop := fun largs w =>
  w.mem = MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad) ∧ ∃ idx : Nat, idx ≤ bs.length ∧
    (ptr.toNat + idx) % 8 = 0 ∧ (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) ∧
    largs = [.int .w64 (ch.zeroExtend 64), .int .w64 (ptr + BitVec.ofNat 64 idx)]

private def strchrnulSwarCond (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) : List Val → WorldState Unit → Prop := fun largs w =>
  w.mem = MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad) ∧ ∃ idx : Nat, idx ≤ bs.length ∧
    (ptr.toNat + idx) % 8 = 0 ∧ (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ ch) ∧
    largs = [.int .w64 (ch.zeroExtend 64), .int .w64 (ptr + BitVec.ofNat 64 idx),
             .int .w64 muslNegOnes64, .int .w64 (ch.zeroExtend 64 * muslOnes64)]

private def strchrnulPtrMeas (ptr : BitVec 64) (bs : List (BitVec 8)) :
    List Val → WorldState Unit → Nat := fun largs _ =>
  match largs with | _ :: .int .w64 pv :: _ => bs.length - (pv - ptr).toNat | _ => 0

private theorem strchrnul_tail_lift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {ch : BitVec 8} {dq : Dfrac} {bs pad : List (BitVec 8)}
    (hnn : 0#8 ∉ bs) (hbnd : ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64)
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        (MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad)) ⊢
      post [.int .w64 (strchrnulPtr ptr ch bs)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strchrnul_l1 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 11, bodyBlocks := [11, 12, 13, 10, 6], exits := [] }
      (strchrnulScanCond ptr ch dq bs pad) (fun _ _ _ => False) := by
  let buf := bs ++ [0#8] ++ pad
  have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [buf]; omega
  have hbndBuf : ptr.toNat + buf.length ≤ 2 ^ 64 := by omega
  refine regionLiftTerm_loop (strchrnulScanCond ptr ch dq bs pad) (strchrnulPtrMeas ptr bs)
    (fun _ _ _ => False) fun m args w F ⟨⟨hwm, idx, hle, hmiss, hargs⟩, hmeas⟩ hExit => ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢; subst hargs
  have hmEq : bs.length - idx = m := by
    dsimp only [strchrnulPtrMeas] at hmeas; rw [ptr_add_sub_toNat ptr (by omega)] at hmeas; exact hmeas
  have hltBuf : idx < buf.length := by omega
  wp_erased_enter
  refine wpOps_load_byte_single hwm hbndBuf hltBuf rfl ?_
  wp_erased_steps; rw [zext64_byte_trunc32, zext64_byte_trunc32, sub_zext32_eq_zero_iff]
  by_cases heq : idx = bs.length
  · subst heq; rw [buf_get_nul bs pad hltBuf, ite_eq_left (by decide)]
    wp_erased_enter; wp_erased_steps; rw [BitVec.zero_or]
    rw [show ptr + BitVec.ofNat 64 bs.length = strchrnulPtr ptr ch bs by
      unfold strchrnulPtr; rw [strchrnulIdx_of_miss (fun j hj => hmiss j hj hj)]]
    exact ret_unit_world hwm hPost
  · have hlt : idx < bs.length := by omega
    have hnz : bs[idx]'hlt ≠ 0#8 := fun h => hnn (h ▸ List.getElem_mem hlt)
    have hnz32 : ((bs[idx]'hlt).zeroExtend 32 == 0#32) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hnz ((zext32_eq_iff _ 0#8).mp h))
    rw [buf_get_lt hlt hltBuf, hnz32, ite_eq_right (by decide)]
    wp_erased_enter; wp_erased_steps
    by_cases hhit : bs[idx]'hlt = ch
    · rw [hhit, ite_eq_right (by simp)]
      wp_erased_enter; wp_erased_steps; wp_erased_enter; wp_erased_steps; rw [BitVec.zero_or]
      rw [show ptr + BitVec.ofNat 64 idx = strchrnulPtr ptr ch bs by
        unfold strchrnulPtr
        rw [strchrnulIdx_of_hit hlt (fun j hj => hmiss j (Nat.lt_trans hj hlt) hj) hhit]]
      exact ret_unit_world hwm hPost
    · rw [ite_eq_left (by simp [beq_eq_false_iff_ne.mpr hhit])]
      wp_erased_enter; wp_erased_steps; rw [bv64_add_ofNat_add ptr idx 1]
      refine hExit 11 _ w (by simp)
        (Or.inl ⟨rfl, ⟨hwm, idx + 1, by omega, miss_step hlt hmiss hhit, rfl⟩, ?_⟩)
      simp only [strchrnulPtrMeas, ptr_add_sub_toNat ptr (by omega : idx + 1 < 2 ^ 64)]; omega

/-- Isolated pure evaluator for `strchrnul_l1` block 8's 15-op SWAR mask + `condBr`
    (keeping `jump` abstract so `wpBlockTerm` is never unfolded during kernel reduction). -/
private theorem strchrnul_b8_pure_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {c64 p negOnes k64 w64 : BitVec 64} {P : SepProp}
    (h : P ⊢
      if (!(((((w64 + negOnes) &&& ~~~w64) |||
          (((w64 ^^^ k64) + negOnes) &&& ~~~(w64 ^^^ k64))) &&& muslHighs64) == 0#64)) then
        jump 11 [.int .w64 c64, .int .w64 p]
      else
        jump 9 [.int .w64 c64, .int .w64 p, .int .w64 negOnes, .int .w64 k64]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (strchrnul_l1.blocks[8]!.ops.drop 1)
      [.int .w64 w64, .int .w64 k64, .int .w64 negOnes, .int .w64 p, .int .w64 c64]
      (fun env' => wpTerm arm64V4Arch .erased envCtx 8 jump post tailPost
        strchrnul_l1.blocks[8]!.term env') := by
  dsimp only [strchrnul_l1, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero]
  rw [← arm64_logic_entails]
  refine wpOps_pure_erased_step_val (v := .int .w64 (w64 ^^^ k64)) rfl ?_; generalize hWx : w64 ^^^ k64 = wx
  refine wpOps_pure_erased_step_val (v := .int .w64 (w64 + negOnes)) rfl ?_; generalize hWm1 : w64 + negOnes = wm1
  refine wpOps_pure_erased_step_val (v := .int .w64 (wx + negOnes)) rfl ?_; generalize hWxm1 : wx + negOnes = wxm1
  refine wpOps_pure_erased_step_val (v := .int .w64 (~~~w64)) rfl ?_; generalize hNw : ~~~w64 = nw
  refine wpOps_pure_erased_step_val (v := .int .w64 (wm1 &&& nw)) rfl ?_; generalize hA1 : wm1 &&& nw = a1
  refine wpOps_pure_erased_step_val (v := .int .w64 (~~~wx)) rfl ?_; generalize hNwx : ~~~wx = nwx
  refine wpOps_pure_erased_step_val (v := .int .w64 (wxm1 &&& nwx)) rfl ?_; generalize hA2 : wxm1 &&& nwx = a2
  refine wpOps_pure_erased_step_val (v := .int .w64 (a1 ||| a2)) rfl ?_; generalize hOr : a1 ||| a2 = or12
  refine wpOps_pure_erased_step_val (v := .int .w64 muslHighs64) rfl ?_
  refine wpOps_pure_erased_step_val (v := .int .w64 (or12 &&& muslHighs64)) rfl ?_; generalize hMask : or12 &&& muslHighs64 = mask
  refine wpOps_pure_erased_step_val (v := .int .w64 0#64) rfl ?_
  refine wpOps_pure_erased_step_val rfl ?_
  generalize evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
    (CorePureOp.cmp CmpPred.slt W.w64) _ = sltVal
  refine wpOps_pure_erased_step_val (v := .bool (mask == 0#64)) rfl ?_
  refine wpOps_pure_erased_step_val (v := .bool false) rfl ?_
  refine wpOps_pure_erased_step_val (v := .bool !(mask == 0#64)) rfl ?_
  refine wpOps_nil_erased ?_; refine ProofLib.V4.Tactics.wpTerm_condBr_erased ?_
  rw [arm64_logic_entails]
  have hEq : mask = (((w64 + negOnes &&& ~~~w64) |||
      ((w64 ^^^ k64) + negOnes &&& ~~~(w64 ^^^ k64))) &&& muslHighs64) := by
    rw [← hMask, ← hOr, ← hA1, ← hA2, ← hWm1, ← hWxm1, ← hNw, ← hNwx, ← hWx]
  change P ⊢ if (!mask == 0#64) = true then jump 11 [.int .w64 c64, .int .w64 p]
    else jump 9 [.int .w64 c64, .int .w64 p, .int .w64 negOnes, .int .w64 k64]
  rw [hEq]; exact h

private theorem strchrnul_swar_lift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {ch : BitVec 8} {dq : Dfrac} {bs pad : List (BitVec 8)}
    (hbnd : ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64)
    (hTail : alignedTailOk ptr (bs.length + 1) pad.length) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strchrnul_l1 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 8, bodyBlocks := [8, 9], exits := [11] }
      (strchrnulSwarCond ptr ch dq bs pad)
      (fun b largs w => b = 11 ∧ strchrnulScanCond ptr ch dq bs pad largs w) := by
  let buf := bs ++ [0#8] ++ pad
  have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [buf]; omega
  have hbndBuf : ptr.toNat + buf.length ≤ 2 ^ 64 := by omega
  refine regionLiftTerm_loop (strchrnulSwarCond ptr ch dq bs pad) (strchrnulPtrMeas ptr bs)
    (fun b largs w => b = 11 ∧ strchrnulScanCond ptr ch dq bs pad largs w)
    fun m args w F ⟨⟨hwm, idx, hle, hAlign, hmiss, hargs⟩, hmeas⟩ hExit => ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢; subst hargs
  have hmEq : bs.length - idx = m := by
    dsimp only [strchrnulPtrMeas] at hmeas; rw [ptr_add_sub_toNat ptr (by omega)] at hmeas; exact hmeas
  have hWordLe : idx + 8 ≤ buf.length := by
    rw [hlenBuf]; exact alignedTailOk_word_le hTail (by omega : idx < bs.length + 1) hAlign
  wp_erased_enter
  refine wpOps_load_word64_single hwm hbndBuf hWordLe rfl ?_
  refine strchrnul_b8_pure_step ?_
  let w64 := Arm64.word64OfBytesLE buf idx
  let k64 := ch.zeroExtend 64 * muslOnes64
  rw [swar_mask_eq w64 k64]
  by_cases hZero : muslHasZero64 w64 ||| muslHasZero64 (w64 ^^^ k64) = 0#64
  · rw [hZero, ite_eq_right (by decide)]
    wp_erased_enter; wp_erased_steps
    have hBytes : ∀ i < 8, wordByte w64 i ≠ 0#8 ∧ wordByte w64 i ≠ ch :=
      (muslStrchrnulMask_eq_zero_iff w64 ch).mp hZero
    have hNextLe : idx + 8 ≤ bs.length := by
      by_cases hle8 : idx + 8 ≤ bs.length
      · exact hle8
      · exfalso
        have hi : bs.length - idx < 8 := by omega
        have hne0 := (hBytes (bs.length - idx) hi).1
        rw [wordByte_word64OfBytesLE hWordLe hi] at hne0
        have hEqIdx : idx + (bs.length - idx) = bs.length := by omega
        have hBufNul : buf[idx + (bs.length - idx)]'(by omega) = 0#8 := by
          simp only [hEqIdx]; exact buf_get_nul bs pad (by simp)
        exact hne0 hBufNul
    rw [bv64_add_ofNat_add ptr idx 8]
    refine hExit 8 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, idx + 8, hNextLe, by omega, ?_, rfl⟩, ?_⟩)
    · intro j hj hjlt
      by_cases hji : j < idx
      · exact hmiss j hj hji
      · have hi : j - idx < 8 := by omega
        have hnec := (hBytes (j - idx) hi).2
        rw [wordByte_word64OfBytesLE hWordLe hi] at hnec
        have hEqJ : idx + (j - idx) = j := by omega
        have hBufJ : buf[idx + (j - idx)]'(by omega) = bs[j]'hj := by
          simp only [hEqJ]; exact buf_get_lt hj (by simp; omega)
        rw [hBufJ] at hnec; exact hnec
    · simp only [strchrnulPtrMeas, ptr_add_sub_toNat ptr (by omega : idx + 8 < 2 ^ 64)]; omega
  · rw [ite_eq_left (by simp [beq_eq_false_iff_ne.mpr hZero])]
    exact hExit 11 _ w (by simp) (Or.inr ⟨by simp, rfl, hwm, idx, hle, hmiss, rfl⟩)

private theorem strchrnul_prologue_lift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {ch : BitVec 8} {dq : Dfrac} {bs pad : List (BitVec 8)}
    (hnn : 0#8 ∉ bs) (hbnd : ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64)
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        (MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad)) ⊢
      post [.int .w64 (strchrnulPtr ptr ch bs)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strchrnul_l1 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 3, bodyBlocks := [3, 4, 5, 2, 6], exits := [7] }
      (strchrnulScanCond ptr ch dq bs pad)
      (fun b largs w => b = 7 ∧ strchrnulAlignedCond ptr ch dq bs pad largs w) := by
  let buf := bs ++ [0#8] ++ pad
  have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [buf]; omega
  have hbndBuf : ptr.toNat + buf.length ≤ 2 ^ 64 := by omega
  refine regionLiftTerm_loop (strchrnulScanCond ptr ch dq bs pad) (strchrnulPtrMeas ptr bs)
    (fun b largs w => b = 7 ∧ strchrnulAlignedCond ptr ch dq bs pad largs w)
    fun m args w F ⟨⟨hwm, idx, hle, hmiss, hargs⟩, hmeas⟩ hExit => ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢; subst hargs
  have hmEq : bs.length - idx = m := by
    dsimp only [strchrnulPtrMeas] at hmeas; rw [ptr_add_sub_toNat ptr (by omega)] at hmeas; exact hmeas
  have hSumLt : ptr.toNat + idx < 2 ^ 64 := by omega
  wp_erased_enter; wp_erased_steps
  by_cases hAlign : (ptr.toNat + idx) % 8 = 0
  · rw [ite_eq_left ((aligned_mod8_iff ptr hSumLt).mpr hAlign)]
    exact hExit 7 _ w (by simp) (Or.inr ⟨by simp, rfl, hwm, idx, hle, hAlign, hmiss, rfl⟩)
  · have hNotAlign : (((ptr + BitVec.ofNat 64 idx) &&& 7#64) == 0#64) = false := by
      cases h : (((ptr + BitVec.ofNat 64 idx) &&& 7#64) == 0#64)
      · rfl
      · exact False.elim (hAlign ((aligned_mod8_iff ptr hSumLt).mp h))
    rw [ite_eq_right (by simp [hNotAlign])]
    have hltBuf : idx < buf.length := by omega
    wp_erased_enter
    refine wpOps_load_byte_single hwm hbndBuf hltBuf rfl ?_
    wp_erased_steps; rw [zext64_byte_trunc32, zext64_byte_trunc32, sub_zext32_eq_zero_iff]
    by_cases heq : idx = bs.length
    · subst heq; rw [buf_get_nul bs pad hltBuf, ite_eq_left (by decide)]
      wp_erased_enter; wp_erased_steps; rw [BitVec.zero_or]
      rw [show ptr + BitVec.ofNat 64 bs.length = strchrnulPtr ptr ch bs by
        unfold strchrnulPtr; rw [strchrnulIdx_of_miss (fun j hj => hmiss j hj hj)]]
      exact ret_unit_world hwm hPost
    · have hlt : idx < bs.length := by omega
      have hnz : bs[idx]'hlt ≠ 0#8 := fun h => hnn (h ▸ List.getElem_mem hlt)
      have hnz32 : ((bs[idx]'hlt).zeroExtend 32 == 0#32) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hnz ((zext32_eq_iff _ 0#8).mp h))
      rw [buf_get_lt hlt hltBuf, hnz32, ite_eq_right (by decide)]
      wp_erased_enter; wp_erased_steps
      by_cases hhit : bs[idx]'hlt = ch
      · rw [hhit, ite_eq_right (by simp)]
        wp_erased_enter; wp_erased_steps; rw [BitVec.zero_or]
        rw [show ptr + BitVec.ofNat 64 idx = strchrnulPtr ptr ch bs by
          unfold strchrnulPtr
          rw [strchrnulIdx_of_hit hlt (fun j hj => hmiss j (Nat.lt_trans hj hlt) hj) hhit]]
        exact ret_unit_world hwm hPost
      · rw [ite_eq_left (by simp [beq_eq_false_iff_ne.mpr hhit])]
        wp_erased_enter; wp_erased_steps; rw [bv64_add_ofNat_add ptr idx 1]
        refine hExit 3 _ w (by simp)
          (Or.inl ⟨rfl, ⟨hwm, idx + 1, by omega, miss_step hlt hmiss hhit, rfl⟩, ?_⟩)
        simp only [strchrnulPtrMeas, ptr_add_sub_toNat ptr (by omega : idx + 1 < 2 ^ 64)]; omega

private theorem strchrnul_nonzero_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {ch : BitVec 8} {dq : Dfrac} {bs pad : List (BitVec 8)}
    (hch : ch ≠ 0#8) (hnn : 0#8 ∉ bs)
    (hbnd : ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64)
    (hTail : alignedTailOk ptr (bs.length + 1) pad.length)
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        (MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad)) ⊢
      post [.int .w64 (strchrnulPtr ptr ch bs)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strchrnul_l1 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], exits := [] }
      (fun args w => w.mem = MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad) ∧
        ∃ x1 : BitVec 64, x1.truncate 8 = ch ∧ args = [.int .w64 ptr, .int .w64 x1])
      (fun _ _ _ => False) := by
  have hFromB7 : RegionLiftTerm arm64V4Arch .erased envCtx cfg strchrnul_l1 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 7, bodyBlocks := [7, 8, 9, 10, 11, 12, 13, 6], exits := [] }
      (strchrnulAlignedCond ptr ch dq bs pad) (fun _ _ _ => False) := by
    refine regionLiftTerm_seq (rv₁ := { entry := 7, bodyBlocks := [7], exits := [8] })
      (midPost := fun b largs w => b = 8 ∧ strchrnulSwarCond ptr ch dq bs pad largs w) rfl ?_ ?_
    · intro args w F ⟨hwm, idx, hle, hAlign, hmiss, hargs⟩ hExit
      simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢; subst hargs
      wp_erased_enter; wp_erased_steps
      rw [bvInsertBits_negOnes64, BitVec.zero_or, sxtw_zext64_byte]
      exact hExit 8 _ w (by simp) ⟨rfl, hwm, idx, hle, hAlign, hmiss, rfl⟩
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb
      refine regionLiftTerm_weaken (exitPost := fun _ _ _ => False) ?_ (fun _ _ h => h.2)
        (fun _ _ _ h => nomatch h)
      refine regionLiftTerm_seq (rv₁ := { entry := 8, bodyBlocks := [8, 9], exits := [11] })
        (midPost := fun b largs w => b = 11 ∧ strchrnulScanCond ptr ch dq bs pad largs w) rfl
        (strchrnul_swar_lift hbnd hTail) ?_
      intro b' hb'; simp only [List.mem_singleton] at hb'; subst hb'
      exact regionLiftTerm_weaken (strchrnul_tail_lift hnn hbnd hPost)
        (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)
  refine regionLiftTerm_seq (rv₁ := { entry := 0, bodyBlocks := [0], exits := [3] })
    (midPost := fun b largs w => b = 3 ∧ strchrnulScanCond ptr ch dq bs pad largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, x1, hx1, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢; subst hargs
    wp_erased_enter; wp_erased_steps
    have hch32 : (ch.zeroExtend 32 == 0#32) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hch ((zext32_eq_iff ch 0#8).mp h))
    have hcond : (!((x1.truncate 32 &&& 0xff#32) == 0#32)) = true := by
      rw [trunc32_and_255_eq, hx1, hch32]; rfl
    rw [ite_eq_left hcond, trunc32_and_255_zext64, hx1, BitVec.zero_or]
    exact hExit 3 _ w (by simp)
      ⟨rfl, hwm, 0, Nat.zero_le _, (fun _ _ h => nomatch h), by rw [BitVec.add_zero]⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    refine regionLiftTerm_weaken (exitPost := fun _ _ _ => False) ?_ (fun _ _ h => h.2)
      (fun _ _ _ h => nomatch h)
    refine regionLiftTerm_seq (rv₁ := { entry := 3, bodyBlocks := [3, 4, 5, 2, 6], exits := [7] })
      (midPost := fun b largs w => b = 7 ∧ strchrnulAlignedCond ptr ch dq bs pad largs w) rfl
      (strchrnul_prologue_lift hnn hbnd hPost) ?_
    intro b' hb'; simp only [List.mem_singleton] at hb'; subst hb'
    exact regionLiftTerm_weaken hFromB7 (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

private theorem strchrnul_zero_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0x18 = none)
    (ptr : BitVec 64) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strchrnulPaddedSpec ptr 0#8 dq bs pad (32 + strlenStack)) := by
  let st := MemState.ofSingleImmut ptr dq (bs ++ [0#8] ++ pad)
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = 1 ∧ spec = V4CallSpec.ofShallowSummaryAt 1 (strlenSummary ptr bs pad) st []
      callsInd := fun _ _ _ => False, callConvs := strchrnul_ccTable }
  have hCode' : ctx ⊢ CodeAtomLoaded strchrnulCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strchrnulCanonAtom pl' :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [strchrnulCanonAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hven)
  have hLower := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit strchrnulCanonAtom pl' ctx
    strchrnul_ccTable strchrnul_cc strchrnul_hints strchrnul_l1 envCtx strlenStack
    (fun _ => strlenStack) rfl (fun _ h => h) hCode' hVen' Generated.StrchrnulV4.strchrnul_atom_ok
    strchrnul_no_tpidr (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hLu hSig hCall => by
      dsimp only [strchrnul_hints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
      rcases hCall with ⟨_, _, rfl⟩; refine ⟨rfl, ?_⟩
      rw [show pl'.resolveTarget (.sym "strlen" false) 0 = pl.symAddr "strlen" by
        simp [pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]]
      have hCcEq : calleeCc = aapcs64CallConv 1 1 0 0 false := by
        have := Option.some.inj hLu; rw [← this]; rfl
      subst hCcEq
      refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl strlenStack)
        (fun rb => by
          change (V4CallSpec.ofShallowSummaryAt 1 (strlenSummary ptr bs pad) st []).pre
            [.int .w64 rb.x0] ⊢ _
          dsimp only [V4CallSpec.ofShallowSummaryAt, strlenSummary, strchrStrlenSpec, st]
          rw [interp_ofSingleImmut]
          refine pure_sepConj_elim_left fun ⟨_, hEq, hnn, hbnd⟩ => ?_
          have hx0 : rb.x0 = ptr := by injection (List.cons.inj hEq).1
          exact pure_sepConj_intro_left ⟨hx0, hnn, hbnd⟩ (Entails.refl _))
        (fun rb rb' => by
          change _ ⊢ (V4CallSpec.ofShallowSummaryAt 1 (strlenSummary ptr bs pad) st []).post
            [.int .w64 rb.x0] [.int .w64 rb'.x0]
          exact roSummary_post_entails rfl rfl fun hRet => ⟨rfl, rfl, by rw [hRet]⟩)
        hstrlen)).forget
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 6], exits := [] })
    (pre := paddedEntryPre ptr 0#8 dq bs pad) (exitPost := fun _ _ _ => False)
    (callSpec := strchrFamilyV4Spec ptr 0#8 dq bs pad (strchrnulPtr ptr 0#8 bs))
    rfl rfl rfl hLower (paddedV4Pre_entails ptr 0#8 dq bs pad _)
    (fun _ ab args w F ⟨hwm, hnn, hbnd, _, x1, hx1, hargs⟩ _ => by
      simp only [arm64_logic_entails, arm64_logic_sepConj]; subst hargs
      wp_erased_enter; wp_erased_steps
      rw [trunc32_and_255_eq, hx1, ite_eq_right (by decide), BitVec.zero_or]
      wp_erased_enter
      have hCall : envCtx.calls 0 1
          (V4CallSpec.ofShallowSummaryAt 1 (strlenSummary ptr bs pad) w.mem []) := by
        rw [hwm]; exact ⟨rfl, rfl, rfl⟩
      refine wpOps_cons_call_world_summary_erased hCall
        (InstOk.of_all_immut rfl rfl rfl) ⟨rfl, hnn, hbnd⟩
        (fun rets outs fresh ⟨hOuts, hFresh, hRets⟩ => ?_)
      subst hOuts; subst hFresh; subst hRets
      dsimp only [strlenSummary, MemState.applyCall, MemState.applyWrites, MemState.applyConsumed,
        MemState.applyFresh, WorldState.withMem]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      wp_erased_steps; wp_erased_enter; wp_erased_steps; rw [BitVec.zero_or]
      rw [← strchrnulPtr_zero_of_no_nul ptr hnn]
      refine ret_unit_world hwm ?_
      dsimp only [strchrFamilyV4Spec]; rw [interp_ofSingleImmut]
      exact pure_sepConj_intro_left rfl (Entails.refl _))

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `__strchrnul(ptr, ch)` when `ch ≠ 0#8`
    (`stackNeed := 32`; dead `strlen` veneer stripped, zero `strlen` hypothesis needed). -/
theorem strchrnul_nonzero_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strchrnulPaddedSpec ptr ch dq bs pad 32) := by
  let pl' := stripStrchrnulVeneer (remapAtomPlacement (fun _ => atom.id) pl)
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strchrnul_ccTable
  have hCode' : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded strchrnulCanonAtom pl' :=
    Entails.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
      (codeAtomLoaded_stripStrchrnulVeneer _)
  have hVen' : CodeAtomLoaded atom pl ⊢ AtomVeneersLoaded strchrnulCanonAtom pl' :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun _ _ _ => rfl)
  have hLower := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit strchrnulCanonAtom pl'
    (CodeAtomLoaded atom pl) strchrnul_ccTable strchrnul_cc strchrnul_hints strchrnul_l1 envCtx
    0 (fun _ => 0) rfl (fun _ h => h) hCode' hVen' Generated.StrchrnulV4.strchrnul_atom_ok
    strchrnul_no_tpidr (fun _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ _ hCall => False.elim hCall)).forget
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], exits := [] })
    (pre := paddedEntryPre ptr ch dq bs pad) (exitPost := fun _ _ _ => False)
    (callSpec := strchrFamilyV4Spec ptr ch dq bs pad (strchrnulPtr ptr ch bs))
    rfl rfl rfl hLower (paddedV4Pre_entails ptr ch dq bs pad _)
    (fun _ ab args w F ⟨hwm, hnn, hbnd, hTail, x1, hx1, hargs⟩ hExit =>
      strchrnul_nonzero_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (onExit := fun out _ => onExit out) hch hnn hbnd hTail
        (by dsimp only [strchrFamilyV4Spec]; rw [interp_ofSingleImmut]
            exact pure_sepConj_intro_left rfl (Entails.refl _))
        args w F ⟨hwm, x1, hx1, hargs⟩ hExit)

/-- `AtomId`-parametric V4 proof for `__strchrnul(ptr, ch)` when `ch ≠ 0#8`. -/
theorem strchrnul_nonzero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac)
    (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strchrnulAtomOf id) pl)
      (strchrnulPaddedSpec ptr ch dq bs pad 32) :=
  strchrnul_nonzero_codeAtom_ok onExit (strchrnulAtomOf id) pl ptr ch dq bs pad hch
    (matches_strchrnulAtomOf id)

/-- Symbol-address V4 proof for `__strchrnul(ptr, ch)` when `ch ≠ 0#8` over any matching atom. -/
theorem strchrnul_nonzero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__strchrnul" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulPaddedSpec ptr ch dq bs pad 32) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strchrnul_nonzero_codeAtom_ok onExit atom pl ptr ch dq bs pad hch hMatch)

/-- General arbitrary-`CodeAtom` V4 proof for `__strchrnul(ptr, ch)` for all `ch : BitVec 8`
    (`stackNeed := 32 + strlenStack`), composing `hstrlen` when `ch = 0#8`. -/
theorem strchrnul_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strchrnulPaddedSpec ptr ch dq bs pad (32 + strlenStack)) := by
  by_cases hch : ch = 0#8
  · subst hch
    exact strchrnul_zero_codeAtom_ok atom hcode hven ptr dq bs pad strlenStack (hstrlen rfl) hMatch
  · exact AbiCallOk.conseq (spec := strchrnulPaddedSpec ptr ch dq bs pad 32)
      (Nat.le_add_right 32 strlenStack) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (AbiCallOk.mono_ctx hcode
        (strchrnul_nonzero_codeAtom_ok onExit atom pl ptr ch dq bs pad hch hMatch))

/-- General `AtomId`-parametric V4 proof for `__strchrnul(ptr, ch)` over `strchrnulAtomOf id`. -/
theorem strchrnul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (id : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded (strchrnulAtomOf id) pl) (hven : pl.veneerAt id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx
      (strchrnulPaddedSpec ptr ch dq bs pad (32 + strlenStack)) :=
  strchrnul_codeAtom_ok (strchrnulAtomOf id) hcode hven ptr ch dq bs pad strlenStack hstrlen
    (matches_strchrnulAtomOf id)

/-- General symbol-address V4 proof for `__strchrnul(ptr, ch)` over any matching `CodeAtom`. -/
theorem strchrnul_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__strchrnul" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrnulCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx
      (strchrnulPaddedSpec ptr ch dq bs pad (32 + strlenStack)) := by
  rw [hsym]
  exact strchrnul_codeAtom_ok atom hcode hven ptr ch dq bs pad strlenStack hstrlen hMatch

end

/-! ## 5. `strchr` Proofs (Compositional & End-to-End) -/

private def strchrnulSummary (ptr : BitVec 64) (ch : BitVec 8) (bs pad : List (BitVec 8)) :
    CallSummary Arm64.RegWidth where
  params := []; consumed := []
  pre := fun args _ _ =>
    ∃ x1 : BitVec 64, args = [.int .w64 ptr, .int .w64 x1] ∧ x1.truncate 8 = ch ∧
      0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64 ∧
      alignedTailOk ptr (bs.length + 1) pad.length
  post := fun _ _ _ rets outs fresh =>
    outs = [] ∧ fresh = [] ∧ rets = [.int .w64 (strchrnulPtr ptr ch bs)]

public section

/-- Compositional arbitrary-`CodeAtom` V4 proof for `strchr(ptr, ch)` (`stackNeed := 32 + calleeStack`)
    from any `__strchrnul` contract. -/
theorem strchr_of_strchrnul_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (calleeStack : Nat)
    (hstrchrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctx
      (strchrnulPaddedSpec ptr ch dq bs pad calleeStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) strchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (strchrPaddedSpec ptr ch dq bs pad (32 + calleeStack)) := by
  let buf := bs ++ [0#8] ++ pad
  let st := MemState.ofSingleImmut ptr dq buf
  let pl' := remapAtomPlacement (fun _ => atom.id) pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = 1 ∧
        spec = V4CallSpec.ofShallowSummaryAt 1 (strchrnulSummary ptr ch bs pad) st []
      callsInd := fun _ _ _ => False, callConvs := strchr_ccTable }
  have hCode' : ctx ⊢ CodeAtomLoaded strchrCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded strchrCanonAtom pl' :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [strchrCanonAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hven)
  have hLower := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit strchrCanonAtom pl' ctx
    strchr_ccTable strchr_cc strchr_hints strchr_l1 envCtx calleeStack (fun _ => calleeStack)
    rfl (fun _ h => h) hCode' hVen' Generated.StrchrV4.strchr_atom_ok strchr_no_tpidr
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hLu hSig hCall => by
      dsimp only [strchr_hints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
      rcases hCall with ⟨_, _, rfl⟩; refine ⟨rfl, ?_⟩
      rw [show pl'.resolveTarget (.sym "__strchrnul" false) 0 = pl.symAddr "__strchrnul" by
        simp [pl', remapAtomPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]]
      have hCcEq : calleeCc = aapcs64CallConv 2 1 0 0 false := by
        have := Option.some.inj hLu; rw [← this]; rfl
      subst hCcEq
      refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl calleeStack)
        (fun rb => by
          change (V4CallSpec.ofShallowSummaryAt 1 (strchrnulSummary ptr ch bs pad) st []).pre
            [.int .w64 rb.x0, .int .w64 rb.x1] ⊢ _
          dsimp only [V4CallSpec.ofShallowSummaryAt, strchrnulSummary, strchrnulPaddedSpec, st, buf]
          rw [interp_ofSingleImmut]
          refine pure_sepConj_elim_left fun ⟨_, x1, hEq, hx1, hnn, hbnd, hTail⟩ => ?_
          have h1 := List.cons.inj hEq
          have hx0 : rb.x0 = ptr := by injection h1.1
          have hx1Eq : rb.x1 = x1 := by injection (List.cons.inj h1.2).1
          exact pure_sepConj_intro_left ⟨hx0, hx1Eq ▸ hx1, hnn, hbnd, hTail⟩ (Entails.refl _))
        (fun rb rb' => by
          change _ ⊢ (V4CallSpec.ofShallowSummaryAt 1 (strchrnulSummary ptr ch bs pad) st []).post
            [.int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 rb'.x0]
          exact roSummary_post_entails rfl rfl fun hRet => ⟨rfl, rfl, by rw [hRet]⟩)
        hstrchrnul)).forget
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0], exits := [] })
    (pre := paddedEntryPre ptr ch dq bs pad) (exitPost := fun _ _ _ => False)
    (callSpec := strchrFamilyV4Spec ptr ch dq bs pad (strchrPtr ptr ch bs))
    rfl rfl rfl hLower (paddedV4Pre_entails ptr ch dq bs pad _)
    (fun _ ab args w F ⟨hwm, hnn, hbnd, hTail, x1, hx1, hargs⟩ _ => by
      simp only [arm64_logic_entails, arm64_logic_sepConj]; subst hargs
      wp_erased_enter; wp_erased_steps
      have hCall : envCtx.calls 0 1
          (V4CallSpec.ofShallowSummaryAt 1 (strchrnulSummary ptr ch bs pad) w.mem []) := by
        rw [hwm]; exact ⟨rfl, rfl, rfl⟩
      refine wpOps_cons_call_world_summary_erased hCall
        (InstOk.of_all_immut rfl rfl rfl) ⟨x1, rfl, hx1, hnn, hbnd, hTail⟩
        (fun rets outs fresh ⟨hOuts, hFresh, hRets⟩ => ?_)
      subst hOuts; subst hFresh; subst hRets
      dsimp only [strchrnulSummary, MemState.applyCall, MemState.applyWrites,
        MemState.applyConsumed, MemState.applyFresh, WorldState.withMem]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have hIdxLe : strchrnulIdx ch bs ≤ bs.length := strchrnulIdx_le ch bs
      have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [buf]; omega
      have hbndBuf : ptr.toNat + buf.length ≤ 2 ^ 64 := by omega
      have hIdxLtBuf : strchrnulIdx ch bs < buf.length := by omega
      have hIdxLtFull : strchrnulIdx ch bs < (bs ++ [0#8]).length := by simp; omega
      refine wpOps_load_byte_single hwm hbndBuf hIdxLtBuf rfl ?_
      wp_erased_steps
      rw [BitVec.zero_or, trunc8_zext64_trunc32, hx1, zext64_byte_trunc32, sub_zext32_eq_zero_iff]
      rw [show buf[strchrnulIdx ch bs]'hIdxLtBuf = (bs ++ [0#8])[strchrnulIdx ch bs]'hIdxLtFull from
        List.getElem_append_left hIdxLtFull]
      have hSpec := strchrPtr_of_strchrnul (ptr := ptr) (c := ch) hnn hIdxLtFull
      have hRes : (if ((bs ++ [0#8])[strchrnulIdx ch bs]'hIdxLtFull == ch) then
          strchrnulPtr ptr ch bs else 0#64) = strchrPtr ptr ch bs := by
        by_cases hEq : (bs ++ [0#8])[strchrnulIdx ch bs]'hIdxLtFull = ch
        · simpa [hEq] using hSpec
        · simpa [hEq, beq_eq_false_iff_ne.mpr hEq] using hSpec
      rw [hRes]; refine ret_unit_world hwm ?_
      dsimp only [strchrFamilyV4Spec]; rw [interp_ofSingleImmut]
      exact pure_sepConj_intro_left rfl (Entails.refl _))

/-- End-to-end arbitrary-`CodeAtom` V4 proof for `strchr(ptr, ch)` when `ch ≠ 0#8`
    (`stackNeed := 64`, zero `strlen` hypothesis needed). -/
theorem strchr_nonzero_codeAtom_ok (onExit : ProcessOutcome → Prop)
    (strchrAtom strchrnulAtom : CodeAtom) (pl : LinkPlacement)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr strchrAtom.id)
      (CodeAtomLoaded strchrAtom pl ∗ CodeAtomLoaded strchrnulAtom pl)
      (strchrPaddedSpec ptr ch dq bs pad 64) :=
  strchr_of_strchrnul_codeAtom_ok strchrAtom (sepConj_elim_left _ _) hven_strchr
    ptr ch dq bs pad 32
    (strchrnul_nonzero_codeAtom_sym_ok hsym_strchrnul (sepConj_elim_right _ _)
      ptr ch dq bs pad hch hMatchStrchrnul)
    hMatchStrchr

/-- End-to-end `AtomId`-parametric V4 proof for `strchr(ptr, ch)` when `ch ≠ 0#8`. -/
theorem strchr_nonzero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (strchrId strchrnulId : AtomId)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulId)
    (hven_strchr : pl.veneerAt strchrId 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8) :
    AbiCallOk onExit (pl.atomAddr strchrId)
      (CodeAtomLoaded (strchrAtomOf strchrId) pl ∗ CodeAtomLoaded (strchrnulAtomOf strchrnulId) pl)
      (strchrPaddedSpec ptr ch dq bs pad 64) :=
  strchr_nonzero_codeAtom_ok onExit (strchrAtomOf strchrId) (strchrnulAtomOf strchrnulId) pl
    hsym_strchrnul hven_strchr ptr ch dq bs pad hch
    (matches_strchrAtomOf strchrId) (matches_strchrnulAtomOf strchrnulId)

/-- End-to-end symbol-address V4 proof for `strchr(ptr, ch)` when `ch ≠ 0#8`. -/
theorem strchr_nonzero_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {strchrAtom strchrnulAtom : CodeAtom}
    (hsym_strchr : pl.symAddr "strchr" = pl.atomAddr strchrAtom.id)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded strchrAtom pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (hch : ch ≠ 0#8)
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrPaddedSpec ptr ch dq bs pad 64) := by
  rw [hsym_strchr]
  exact strchr_of_strchrnul_codeAtom_ok strchrAtom hcode_strchr hven_strchr ptr ch dq bs pad 32
    (strchrnul_nonzero_codeAtom_sym_ok hsym_strchrnul hcode_strchrnul ptr ch dq bs pad hch
      hMatchStrchrnul)
    hMatchStrchr

/-- End-to-end arbitrary-`CodeAtom` V4 proof for `strchr(ptr, ch)` for all `ch : BitVec 8`
    (`stackNeed := 64 + strlenStack`). -/
theorem strchr_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (strchrAtom strchrnulAtom : CodeAtom)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded strchrAtom pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (hven_strchrnul : pl.veneerAt strchrnulAtom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr strchrAtom.id) ctx
      (strchrPaddedSpec ptr ch dq bs pad (64 + strlenStack)) :=
  AbiCallOk.conseq (spec := strchrPaddedSpec ptr ch dq bs pad (32 + (32 + strlenStack)))
    (by omega : 32 + (32 + strlenStack) ≤ 64 + strlenStack)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (strchr_of_strchrnul_codeAtom_ok strchrAtom hcode_strchr hven_strchr ptr ch dq bs pad
      (32 + strlenStack)
      (strchrnul_codeAtom_sym_ok hsym_strchrnul hcode_strchrnul hven_strchrnul ptr ch dq bs pad
        strlenStack hstrlen hMatchStrchrnul)
      hMatchStrchr)

/-- End-to-end `AtomId`-parametric V4 proof for `strchr(ptr, ch)` for all `ch : BitVec 8`. -/
theorem strchr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (strchrId strchrnulId : AtomId)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulId)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded (strchrAtomOf strchrId) pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded (strchrnulAtomOf strchrnulId) pl)
    (hven_strchr : pl.veneerAt strchrId 0x10 = none)
    (hven_strchrnul : pl.veneerAt strchrnulId 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack)) :
    AbiCallOk onExit (pl.atomAddr strchrId) ctx
      (strchrPaddedSpec ptr ch dq bs pad (64 + strlenStack)) :=
  strchr_codeAtom_ok (strchrAtomOf strchrId) (strchrnulAtomOf strchrnulId)
    hsym_strchrnul hcode_strchr hcode_strchrnul hven_strchr hven_strchrnul
    ptr ch dq bs pad strlenStack hstrlen
    (matches_strchrAtomOf strchrId) (matches_strchrnulAtomOf strchrnulId)

/-- End-to-end symbol-address V4 proof for `strchr(ptr, ch)` for all `ch : BitVec 8`. -/
theorem strchr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {strchrAtom strchrnulAtom : CodeAtom}
    (hsym_strchr : pl.symAddr "strchr" = pl.atomAddr strchrAtom.id)
    (hsym_strchrnul : pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id)
    (hcode_strchr : ctx ⊢ CodeAtomLoaded strchrAtom pl)
    (hcode_strchrnul : ctx ⊢ CodeAtomLoaded strchrnulAtom pl)
    (hven_strchr : pl.veneerAt strchrAtom.id 0x10 = none)
    (hven_strchrnul : pl.veneerAt strchrnulAtom.id 0x18 = none)
    (ptr : BitVec 64) (ch : BitVec 8) (dq : Dfrac) (bs pad : List (BitVec 8)) (strlenStack : Nat)
    (hstrlen : ch = 0#8 →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strchrStrlenSpec ptr dq bs pad strlenStack))
    (hMatchStrchr : matchesCodeAtomTemplate (fun _ => strchrAtom.id) strchrCanonAtom strchrAtom = true := by decide)
    (hMatchStrchrnul : matchesCodeAtomTemplate (fun _ => strchrnulAtom.id) strchrnulCanonAtom strchrnulAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strchr") ctx
      (strchrPaddedSpec ptr ch dq bs pad (64 + strlenStack)) := by
  rw [hsym_strchr]
  exact strchr_codeAtom_ok strchrAtom strchrnulAtom hsym_strchrnul hcode_strchr hcode_strchrnul
    hven_strchr hven_strchrnul ptr ch dq bs pad strlenStack hstrlen hMatchStrchr hMatchStrchrnul

end

end VerifiedLibraries.Musl
