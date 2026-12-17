/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes
import VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft

/-!
# Musl `pthread_getattr_np` & Parametric String/Env Helpers (`VerifiedLibraries.MuslRust.Proofs.Pthread.GetattrNp`)

Placement-generic `AtomSep` specifications for:
- `pthread_getattr_np` (`208 B`, `stackNeed := 48`, registered as `@[fn_spec "pthread_getattr_np"]`)
- `__procfdname` (`152 B`, `stackNeed := 0`, small single-digit fd spec `procfdname_small_sym_ok`)
- `__strchrnul` (`168 B`, `stackNeed := 32`, parametric over callee `strlen`)
- `getenv` (`136 B`, `stackNeed := 48`, parametric over callees `__strchrnul` and `strncmp`)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- ASCII byte for decimal digit `d` (`0 ≤ d < 10`). -/
@[expose] public def decimalDigitAscii (d : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (0x30 + d)

private theorem ptsTo_focus_byte_eq (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (h : idx < bs.length) :
    ptsTo base dq bs =
      (ptsToU8 (base + BitVec.ofNat 64 idx) dq bs[idx] ∗ PtsToFocusedRest base dq bs idx 1) :=
  ptsTo_focus_eq_simplified rfl (by omega) (by
    rw [← AtomSep.Pure.drop_take_eq_readSlice, List.drop_eq_getElem_cons h]; rfl)

private theorem ptsTo_focus_u64_eq (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (h : idx + 8 ≤ bs.length) :
    ptsTo base dq bs =
      (ptsToU64 (base + BitVec.ofNat 64 idx) dq (word64OfBytesLE bs idx) ∗
        PtsToFocusedRest base dq bs idx 8) :=
  ptsTo_focus_eq_simplified rfl h (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h).symm

public section

@[expose] def procfdnameSmallCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded procfdnameAtom pl
instance (pl : LinkPlacement) : SepPersistent (procfdnameSmallCode pl) := inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))
@[expose] def procfdnameSmallPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "__procfdname" = pl.atomAddr procfdnameAtom.id

@[expose] def strchrnulParamCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded strchrnulAtom pl
instance (pl : LinkPlacement) : SepPersistent (strchrnulParamCode pl) := inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))
@[expose] def strchrnulParamPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "__strchrnul" = pl.atomAddr strchrnulAtom.id ∧
  pl.veneerAt strchrnulAtom.id 0x18 = none

@[expose] def getenvParamCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded getenvAtom pl
instance (pl : LinkPlacement) : SepPersistent (getenvParamCode pl) := inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))
@[expose] def getenvParamPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "getenv" = pl.atomAddr getenvAtom.id ∧
  pl.veneerAt getenvAtom.id 0x18 = none ∧
  pl.veneerAt getenvAtom.id 0x64 = none

@[expose] def pthreadGetattrNpCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded pthread_getattr_npAtom pl
instance (pl : LinkPlacement) : SepPersistent (pthreadGetattrNpCode pl) := inferInstanceAs (SepPersistent (CodeAtomLoaded _ _))
@[expose] def pthreadGetattrNpPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "pthread_getattr_np" = pl.atomAddr pthread_getattr_npAtom.id

/-- Byte sequence `"/proc/self/fd/"` (14 bytes). -/
@[expose] def procSelfFdPrefix : List (BitVec 8) :=
  [0x2f#8, 0x70#8, 0x72#8, 0x6f#8, 0x63#8, 0x2f#8, 0x73#8, 0x65#8,
   0x6c#8, 0x66#8, 0x2f#8, 0x66#8, 0x64#8, 0x2f#8]

/-- Contract for `__procfdname(buf, fd)` on single-digit `fd < 10` (`"/proc/self/fd/<d>\0"`, 16 bytes). -/
@[expose] def procfdnameSmallSpec (bufPtr : BitVec 64) (fd : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = bufPtr ∧ rb.x1.truncate 32 = fd ∧ fd.toNat < 10⌝ ∗ ptsToUninit bufPtr 16
  post _ _ := ptsTo bufPtr .full (procSelfFdPrefix ++ [decimalDigitAscii fd.toNat, 0#8])

/-- Contract for `__strchrnul(s, 0)` delegating to `strlen(s)` (`stackNeed := 32 + strlenStack`). -/
@[expose] def strchrnulParamZeroSpec (strlenStack : Nat) (sPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32 + strlenStack
  pre rb := ⌜rb.x0 = sPtr ∧ rb.x1.truncate 8 = 0#8⌝ ∗ ptsTo sPtr sdq (bs ++ [0#8])
  post _ rb := ⌜rb.x0 = sPtr + BitVec.ofNat 64 bs.length⌝ ∗ ptsTo sPtr sdq (bs ++ [0#8])

/-- Contract for `getenv(name)` when `__environ == NULL` (empty environment), returning `NULL` (`0#64`). -/
@[expose] def getenvParamNullSpec (subStack : Nat) (namePtr envVarAddr : BitVec 64) (ndq edq : Dfrac)
    (nameBs : List (BitVec 8)) (stopIdx : Nat) : AbiSpec where
  stackNeed := 48 + subStack
  pre rb :=
    ⌜rb.x0 = namePtr ∧ stopIdx ≤ nameBs.length ∧ nameBs.length + 1 < 2 ^ 64⌝ ∗
    ptsTo namePtr ndq (nameBs ++ [0#8]) ∗
    ptsToU64 envVarAddr edq 0#64
  post _ rb :=
    ⌜rb.x0 = 0#64⌝ ∗
    ptsTo namePtr ndq (nameBs ++ [0#8]) ∗
    ptsToU64 envVarAddr edq 0#64

/-- Contract for `pthread_getattr_np(thread, attr)` on a thread with non-null `stack`
    (`thread->stack != 0`, avoiding the main-thread `mremap` stack probe). -/
@[expose] def pthreadGetattrNpSpec (tPtr attrPtr : BitVec 64) (tdq : Dfrac)
    (detachState : BitVec 32) (stackPtr stackSize guardSize : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre rb :=
    ⌜rb.x0 = tPtr ∧ rb.x1 = attrPtr ∧ stackPtr ≠ 0#64⌝ ∗
    ptsToU32 (tPtr + 0x28#64) tdq detachState ∗
    ptsToU64 (tPtr + 0x48#64) tdq stackPtr ∗
    ptsToU64 (tPtr + 0x50#64) tdq stackSize ∗
    ptsToU64 (tPtr + 0x58#64) tdq guardSize ∗
    ptsToUninit attrPtr 56
  post _ rb :=
    ⌜rb.x0.truncate 32 = 0#32⌝ ∗
    ptsToU32 (tPtr + 0x28#64) tdq detachState ∗
    ptsToU64 (tPtr + 0x48#64) tdq stackPtr ∗
    ptsToU64 (tPtr + 0x50#64) tdq stackSize ∗
    ptsToU64 (tPtr + 0x58#64) tdq guardSize ∗
    ptsToU64 attrPtr .full stackSize ∗
    ptsToU64 (attrPtr + 8#64) .full guardSize ∗
    ptsToU64 (attrPtr + 16#64) .full stackPtr ∗
    ptsToU32 (attrPtr + 24#64) .full (if (2#32 : BitVec 32).slt detachState then 1#32 else 0#32) ∗
    ptsToU32 (attrPtr + 28#64) .full 0#32 ∗
    ptsToU64 (attrPtr + 32#64) .full 0#64 ∗
    ptsToU64 (attrPtr + 40#64) .full 0#64 ∗
    ptsToU64 (attrPtr + 48#64) .full 0#64

/-- Index of the first byte in `bs` equal to `0#8` or `c` (or `bs.length` if neither occurs). -/
@[expose] def strchrnulParamIdx : List (BitVec 8) → BitVec 8 → Nat
  | [], _ => 0
  | b :: rest, c => if b = 0#8 ∨ b = c then 0 else 1 + strchrnulParamIdx rest c

/-- Contract for `__strchrnul(s, c)` when `c ≠ 0#8` (`stackNeed := 32`, no callees).
    Requires `pad` covering the final aligned 8-byte SWAR load
    (`7 ≤ pad.length ∨ (sPtr.toNat + s.length + 1 + pad.length) % 8 = 0`). -/
@[expose] def strchrnulParamNonzeroSpec (sPtr : BitVec 64) (sdq : Dfrac) (c : BitVec 8)
    (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1.truncate 8 = c ∧ c ≠ 0#8 ∧ 0#8 ∉ s ∧
      sPtr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 ∧
      (7 ≤ pad.length ∨ (sPtr.toNat + s.length + 1 + pad.length) % 8 = 0)⌝ ∗
    ptsTo sPtr sdq (s ++ [0#8] ++ pad)
  post _ rb :=
    ⌜rb.x0 = sPtr + BitVec.ofNat 64 (strchrnulParamIdx s c)⌝ ∗
    ptsTo sPtr sdq (s ++ [0#8] ++ pad)

/-- General contract for `__strchrnul(s, c)` covering both `c = 0#8` (delegating to `strlen`)
    and `c ≠ 0#8` (SWAR scan). -/
@[expose] def strchrnulParamSpec (strlenStack : Nat) (sPtr : BitVec 64) (sdq : Dfrac) (c : BitVec 8)
    (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32 + strlenStack
  pre rb :=
    ⌜rb.x0 = sPtr ∧ rb.x1.truncate 8 = c ∧ 0#8 ∉ s ∧
      sPtr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 ∧
      (c = 0#8 ∨ 7 ≤ pad.length ∨ (sPtr.toNat + s.length + 1 + pad.length) % 8 = 0)⌝ ∗
    ptsTo sPtr sdq (s ++ [0#8] ++ pad)
  post _ rb :=
    ⌜rb.x0 = sPtr + BitVec.ofNat 64 (strchrnulParamIdx s c)⌝ ∗
    ptsTo sPtr sdq (s ++ [0#8] ++ pad)

/-- Little-endian byte serialization of a NULL-terminated `char **envp` pointer array. -/
@[expose] def muslEnvPtrsBytes (entries : List (BitVec 64 × List (BitVec 8))) : List (BitVec 8) :=
  entries.flatMap (fun e => leBytes64 e.1) ++ leBytes64 0#64

/-- Separation-logic ownership of all NUL-terminated environment strings in `entries`. -/
@[expose] def muslEnvStringsPtsTo (dq : Dfrac) : List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (p, s) :: rest =>
    ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo p dq (s ++ [0#8]) ∗
    muslEnvStringsPtsTo dq rest

/-- Separation-logic ownership of a non-null `char **envp` array and its NUL-terminated strings. -/
@[expose] def muslEnvArrayPtsTo (envp : BitVec 64) (dqArr dqStr : Dfrac)
    (entries : List (BitVec 64 × List (BitVec 8))) : SepProp :=
  ⌜envp.toNat + (entries.length + 1) * 8 ≤ 2 ^ 64⌝ ∗
  ptsTo envp dqArr (muslEnvPtrsBytes entries) ∗
  muslEnvStringsPtsTo dqStr entries

/-- Pure musl `getenv` lookup returning `some (valPtr, valBytes)` for the first entry matching
    `name ++ "=" ++ valBytes`, or `none` if absent. -/
@[expose] def muslEnvLookupVal (name : List (BitVec 8)) :
    List (BitVec 64 × List (BitVec 8)) → Option (BitVec 64 × List (BitVec 8))
  | [] => none
  | (p, s) :: rest =>
    if s.take name.length = name ∧ s[name.length]? = some 0x3d#8 then
      some (p + BitVec.ofNat 64 (name.length + 1), s.drop (name.length + 1))
    else
      muslEnvLookupVal name rest

/-- Pointer returned by musl `getenv(name)` over `entries` (`0#64` when absent). -/
@[expose] def muslEnvLookup (name : List (BitVec 8))
    (entries : List (BitVec 64 × List (BitVec 8))) : BitVec 64 :=
  match muslEnvLookupVal name entries with
  | none => 0#64
  | some (vp, _) => vp

/-- General musl 1.2.5 contract for `getenv(name)` supporting both `envp = NULL` and
    arbitrary non-null `__environ` arrays (`entries`), parameterized over `strncmp`. -/
@[expose] def getenvParamSpec (subStack : Nat) (namePtr envVarAddr : BitVec 64)
    (ndq edq dqArr dqStr : Dfrac) (nameBs namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8))) : AbiSpec where
  stackNeed := 48 + subStack
  pre rb :=
    ⌜rb.x0 = namePtr ∧ 0#8 ∉ nameBs ∧
      namePtr.toNat + nameBs.length + 1 + namePad.length ≤ 2 ^ 64⌝ ∗
    ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
    ptsToU64 envVarAddr edq envp ∗
    (if envp = 0#64 then emp else muslEnvArrayPtsTo envp dqArr dqStr entries)
  post _ rb :=
    ⌜rb.x0 =
      if envp = 0#64 ∨ nameBs = [] ∨ 0x3d#8 ∈ nameBs then 0#64
      else muslEnvLookup nameBs entries⌝ ∗
    ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
    ptsToU64 envVarAddr edq envp ∗
    (if envp = 0#64 then emp else muslEnvArrayPtsTo envp dqArr dqStr entries)

end

private theorem uninit_of_ptsTo_ms {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hp
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem readSlice_one_getD_ms (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (Pure.readSlice bs i 1).getD 0 0#8 = bs[i] := by
  simp only [Pure.readSlice, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero,
    List.getD, List.getElem?_cons_zero, Option.getD_some]

/-! ## 1. `__procfdname` (`152 B`) -/

private theorem proc_prefix_join (base : BitVec 64) (d : BitVec 8) :
    ptsToU64 base .full 0x65732f636f72702f#64 ∗
    ptsToU32 (base + 8#64) .full 0x662f666c#32 ∗
    ptsToU16 (base + 12#64) .full 0x2f64#16 ∗
    ptsTo (base + 14#64) .full [d, 0#8] =
    ptsTo base .full (procSelfFdPrefix ++ [d, 0#8]) := by
  have h1 : leBytes64 0x65732f636f72702f#64 = [0x2f#8, 0x70#8, 0x72#8, 0x6f#8, 0x63#8, 0x2f#8, 0x73#8, 0x65#8] := by decide
  have h2 : leBytes32 0x662f666c#32 = [0x6c#8, 0x66#8, 0x2f#8, 0x66#8] := by decide
  have h3 : leBytes16 0x2f64#16 = [0x64#8, 0x2f#8] := by decide
  change ptsTo base .full (leBytes64 _) ∗ ptsTo (base + 8#64) .full (leBytes32 _) ∗
    ptsTo (base + 12#64) .full (leBytes16 _) ∗ ptsTo (base + 14#64) .full [d, 0#8] = _
  rw [h1, h2, h3]
  have ha12 : base + 12#64 + 2#64 = base + 14#64 := by bv_omega
  have ha8 : base + 8#64 + 4#64 = base + 12#64 := by bv_omega
  have hc1 := (ptsTo_append (addr := base + 12#64) (dq := .full) (bs1 := [0x64#8, 0x2f#8]) (bs2 := [d, 0#8]) (by simp)).symm
  simp only [List.length_cons, List.length_nil] at hc1; rw [ha12] at hc1
  have hc2 := (ptsTo_append (addr := base + 8#64) (dq := .full) (bs1 := [0x6c#8, 0x66#8, 0x2f#8, 0x66#8]) (bs2 := [0x64#8, 0x2f#8, d, 0#8]) (by simp)).symm
  simp only [List.length_cons, List.length_nil] at hc2; rw [ha8] at hc2
  have hc3 := (ptsTo_append (addr := base) (dq := .full) (bs1 := [0x2f#8, 0x70#8, 0x72#8, 0x6f#8, 0x63#8, 0x2f#8, 0x73#8, 0x65#8])
    (bs2 := [0x6c#8, 0x66#8, 0x2f#8, 0x66#8, 0x64#8, 0x2f#8, d, 0#8]) (by simp)).symm
  simp only [List.length_cons, List.length_nil] at hc3
  rw [hc1]; simp only [List.cons_append, List.nil_append]
  rw [hc2]; simp only [List.cons_append, List.nil_append]
  have h8 : BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 := rfl
  rw [h8] at hc3; rw [hc3]; rfl

public theorem procfdname_small_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr : BitVec 64) (fd : BitVec 32)
    (hpl : procfdnameSmallPlacementOk pl) (hcode : ctx ⊢ procfdnameSmallCode pl) :
    AbiCallOk onExit (pl.symAddr "__procfdname") ctx (procfdnameSmallSpec bufPtr fd) := by
  unfold procfdnameSmallPlacementOk at hpl; unfold procfdnameSmallCode at hcode
  rw [hpl]
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [procfdnameSmallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = bufPtr ∧ rb0.x1.truncate 32 = fd ∧ fd.toNat < 10⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗ ptsToUninit bufPtr 16))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hfd⟩ => ?_)
  rw [← hx0]
  have hsp : ptsToUninit rb0.x0 16 =
      ptsToUninit rb0.x0 8 ∗ ptsToUninit (rb0.x0 + 8#64) 4 ∗
      ptsToUninit (rb0.x0 + 12#64) 2 ∗ ptsToUninit (rb0.x0 + 14#64) 2 := by
    have h1 := ptsToUninit_split rb0.x0 8 8 (by omega)
    have h2 := ptsToUninit_split (rb0.x0 + 8#64) 4 4 (by omega)
    have h3 := ptsToUninit_split (rb0.x0 + 12#64) 2 2 (by omega)
    have ha2 : rb0.x0 + 8#64 + 4#64 = rb0.x0 + 12#64 := by bv_omega
    have ha3 : rb0.x0 + 12#64 + 2#64 = rb0.x0 + 14#64 := by bv_omega
    rw [ha2] at h2; rw [ha3] at h3; rw [h1, h2, h3]
  have hsp14 : ptsToUninit (rb0.x0 + 14#64) 2 =
      ptsToUninit (rb0.x0 + 14#64) 1 ∗ ptsToUninit (rb0.x0 + 15#64) 1 := by
    have h := ptsToUninit_split (rb0.x0 + 14#64) 1 1 (by omega)
    have ha : rb0.x0 + 14#64 + 1#64 = rb0.x0 + 15#64 := by bv_omega
    rwa [ha] at h
  rw [hsp, hsp14]
  sym_steps
  sym_branch hcbz
  · -- `fd = 0`: `strh w1, [x0, #0xe]` with `w1 = 0x30`
    have hfd0 : fd.toNat = 0 := by
      have hz : fd = 0#32 := by simpa [hx1] using hcbz
      rw [hz]; rfl
    refine uninit_of_ptsTo_ms (addr := rb0.x0 + 14#64) (bs := [0#8]) (n := 1) (by sep_perm) rfl ?_
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (rb0.x0 + 14#64) 1 ∗ ptsToUninit (rb0.x0 + 15#64) 1) ∗ _)
        (sepConj_mono (Entails.of_eq hsp14.symm) Entails.rfl)) ?_
    sym_steps
    have hjoin := proc_prefix_join rb0.x0 (decimalDigitAscii fd.toNat)
    have hstr0 : leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))) =
        [decimalDigitAscii fd.toNat, 0#8] := by rw [hfd0]; decide
    have hval32 : BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 26220#64) &&& 18446744069414649855#64 ||| 1714356224#64) =
        0x662f666c#32 := by decide
    have hval16 : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 12132#64)) = 0x2f64#16 := by decide
    rw [hval32, hval16, hstr0]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 rb0.x0 .full 0x65732f636f72702f#64 ∗ ptsToU32 (rb0.x0 + 8#64) .full 0x662f666c#32 ∗
            ptsToU16 (rb0.x0 + 12#64) .full 0x2f64#16 ∗ ptsTo (rb0.x0 + 14#64) .full [decimalDigitAscii fd.toNat, 0#8]) ∗ _)
        (sepConj_mono (Entails.of_eq hjoin) Entails.rfl)) ?_
    sym_ret!
  · -- `1 ≤ fd < 10`: 1 iteration of count loop (`w4 = 15`), 1 iteration of write loop (`buf[15] = 0`, `buf[14] = '0' + fd`)
    have hfd_pos : 1 ≤ fd.toNat := by
      have hnz : fd ≠ 0#32 := by simpa [hx1] using hcbz
      exact Classical.byContradiction fun h => by
        apply hnz; apply BitVec.eq_of_toNat_eq; simp; omega
    sym_steps
    sym_branch hhi1
    · exfalso
      have h : (BitVec.truncate 32 9#64).toNat < fd.toNat := by
        have h1 : (BitVec.truncate 32 9#64).toNat <
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))).toNat := by
          simpa [BitVec.lt_def] using hhi1
        have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1)) = fd := by rw [← hx1]; bv_solve
        rwa [h2] at h1
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h; omega
    · have hfd_div0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) *
          BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))) >>> 35 = 0#64 := by
        rw [hx1]
        have hfd_cases : ∀ k : Fin 10,
            (BitVec.zeroExtend 64 (BitVec.ofNat 32 k.val) *
              BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))) >>> 35 = 0#64 := by
          decide
        have heq : fd = BitVec.ofNat 32 fd.toNat := by simp
        rw [heq]; exact hfd_cases ⟨fd.toNat, hfd⟩
      have hw4_15 : BitVec.zeroExtend 64 (BitVec.truncate 32 14#64 + BitVec.truncate 32 1#64) = 15#64 := by decide
      have hw4_14 : BitVec.zeroExtend 64 (BitVec.truncate 32 15#64 - BitVec.truncate 32 1#64) = 14#64 := by decide
      have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      have hmov1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1)) = BitVec.truncate 32 rb0.x1 := by bv_solve
      simp only [hubfm, ↓reduceIte, hmov1, hfd_div0, hw4_15]
      sym_steps 5
      rw [hw4_14]
      sym_steps 7
      sym_branch hhi2
      · exfalso
        have h : (BitVec.truncate 32 9#64).toNat < fd.toNat := by
          rw [hx1] at hhi2; simpa [BitVec.lt_def] using hhi2
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h; omega
      · sym_steps
        have hval32 : BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 26220#64) &&& 18446744069414649855#64 ||| 1714356224#64) =
            0x662f666c#32 := by decide
        have hval16 : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 12132#64)) = 0x2f64#16 := by decide
        rw [hfd_div0, hval32, hval16]
        have hdig : BitVec.truncate 8
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 rb0.x1 - (BitVec.truncate 32 0#64 + BitVec.truncate 32 0#64 <<< 2) <<< 1 +
                BitVec.truncate 32 48#64)) =
            decimalDigitAscii fd.toNat := by
          rw [hx1]; apply BitVec.eq_of_toNat_eq
          simp only [decimalDigitAscii, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
            BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          omega
        have htr0 : BitVec.truncate 8 0#64 = 0#8 := rfl
        rw [hdig, htr0]
        have hjoin14 : ptsTo (rb0.x0 + 14#64) .full [decimalDigitAscii fd.toNat] ∗
            ptsTo (rb0.x0 + 15#64) .full [0#8] = ptsTo (rb0.x0 + 14#64) .full [decimalDigitAscii fd.toNat, 0#8] := by
          have h := (ptsTo_append (addr := rb0.x0 + 14#64) (dq := .full)
            (bs1 := [decimalDigitAscii fd.toNat]) (bs2 := [0#8]) (by simp)).symm
          have ha : rb0.x0 + 14#64 + 1#64 = rb0.x0 + 15#64 := by bv_omega
          simpa [ha] using h
        have hjoin := proc_prefix_join rb0.x0 (decimalDigitAscii fd.toNat)
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
              (ptsTo (rb0.x0 + 14#64) .full [decimalDigitAscii fd.toNat] ∗ ptsTo (rb0.x0 + 15#64) .full [0#8]) ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hjoin14) Entails.rfl)
              (Entails.trans (by sep_perm : _ ⊢
                  (ptsToU64 rb0.x0 .full 0x65732f636f72702f#64 ∗ ptsToU32 (rb0.x0 + 8#64) .full 0x662f666c#32 ∗
                    ptsToU16 (rb0.x0 + 12#64) .full 0x2f64#16 ∗ ptsTo (rb0.x0 + 14#64) .full [decimalDigitAscii fd.toNat, 0#8]) ∗ _)
                (sepConj_mono (Entails.of_eq hjoin) Entails.rfl)))) ?_
        sym_ret!

/-! ## 2. `__strchrnul` (`168 B`, `c = 0` path delegating to `strlen`) -/

public theorem strchrnul_param_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (strlenStack : Nat) (sPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (hpl : strchrnulParamPlacementOk pl)
    (hcode : ctx ⊢ strchrnulParamCode pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      { stackNeed := strlenStack
        pre := fun rb => ⌜rb.x0 = sPtr⌝ ∗ ptsTo sPtr sdq (bs ++ [0#8])
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo sPtr sdq (bs ++ [0#8]) }) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulParamZeroSpec strlenStack sPtr sdq bs) := by
  obtain ⟨hsym, hven18⟩ := hpl
  unfold strchrnulParamCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [strchrnulParamZeroSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = sPtr ∧ rb0.x1.truncate 8 = 0#8⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + strlenStack) ∗ ptsTo sPtr sdq (bs ++ [0#8])))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  sym_branch hnz
  · exfalso
    have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64) ≠ 0#32 := by
      simpa using hnz
    have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64) = 0#32 := by
      have : rb0.x1.truncate 8 = 0#8 := hx1; bv_solve
    exact h1 h2
  · sym_call (hstrlen)
    apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 bs.length) (by sep_frame)
    intro hlen
    sym_steps
    rw [hlen, hx0]
    sym_stack_free
    sym_ret!

/-! ## 3. `getenv` (`136 B`, `__environ == NULL` path) -/

public theorem getenv_param_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (subStack : Nat) (namePtr : BitVec 64) (ndq edq : Dfrac)
    (nameBs : List (BitVec 8)) (stopIdx : Nat)
    (hpl : getenvParamPlacementOk pl)
    (hcode : ctx ⊢ getenvParamCode pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "__environ" false))
    (hstrchrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctx
      { stackNeed := subStack
        pre := fun rb => ⌜rb.x0 = namePtr ∧ rb.x1.truncate 32 = 61#32⌝ ∗ ptsTo namePtr ndq (nameBs ++ [0#8])
        post := fun _ rb' => ⌜rb'.x0 = namePtr + BitVec.ofNat 64 stopIdx⌝ ∗ ptsTo namePtr ndq (nameBs ++ [0#8]) }) :
    AbiCallOk onExit (pl.symAddr "getenv") ctx
      (getenvParamNullSpec subStack namePtr (pl.symAddr "__environ") ndq edq nameBs stopIdx) := by
  obtain ⟨hsym, hven18, hven64⟩ := hpl
  unfold getenvParamCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getenvParamNullSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = namePtr ∧ stopIdx ≤ nameBs.length ∧ nameBs.length + 1 < 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + subStack) ∗
        ptsTo namePtr ndq (nameBs ++ [0#8]) ∗ ptsToU64 (pl.symAddr "__environ") edq 0#64))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hstop, hlen_lt⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call (hstrchrnul)
  apply Reaches.assert_pure (φ := rb_ret.x0 = namePtr + BitVec.ofNat 64 stopIdx) (by sep_frame)
  intro hret0
  sym_steps
  sym_branch heq0
  · -- `stopIdx == 0` -> return `NULL`
    sym_steps; sym_stack_free; sym_ret!
  · -- `stopIdx > 0`: read `name[stopIdx]`
    rw [hret0]
    have hidx_lt : stopIdx < (nameBs ++ [0#8]).length := by simp; omega
    have hstop_lt64 : stopIdx < 2 ^ 64 := by omega
    have hfull_lt64 : (nameBs ++ [0#8]).length < 2 ^ 64 := by simp; omega
    have hbyte_split : ptsTo namePtr ndq (nameBs ++ [0#8]) =
        ptsTo namePtr ndq ((nameBs ++ [0#8]).take stopIdx) ∗
        ptsToU8 (namePtr + BitVec.ofNat 64 stopIdx) ndq (nameBs ++ [0#8])[stopIdx] ∗
        ptsTo (namePtr + BitVec.ofNat 64 (stopIdx + 1)) ndq ((nameBs ++ [0#8]).drop (stopIdx + 1)) := by
      have h1 := ptsTo_append (addr := namePtr) (dq := ndq)
        (bs1 := (nameBs ++ [0#8]).take stopIdx) (bs2 := (nameBs ++ [0#8]).drop stopIdx)
        (by rw [← List.length_append, List.take_append_drop]; omega)
      have htake_len : ((nameBs ++ [0#8]).take stopIdx).length = stopIdx := List.length_take_of_le (by omega)
      rw [List.take_append_drop, htake_len] at h1
      have hdrop : (nameBs ++ [0#8]).drop stopIdx = (nameBs ++ [0#8])[stopIdx] :: (nameBs ++ [0#8]).drop (stopIdx + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      have h2 := ptsTo_append (addr := namePtr + BitVec.ofNat 64 stopIdx) (dq := ndq)
        (bs1 := [(nameBs ++ [0#8])[stopIdx]]) (bs2 := (nameBs ++ [0#8]).drop (stopIdx + 1))
        (by simp; omega)
      have ha : namePtr + BitVec.ofNat 64 stopIdx + 1#64 = namePtr + BitVec.ofNat 64 (stopIdx + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at h2
      rw [ha] at h2
      rw [h1, hdrop, h2]; rfl
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsTo namePtr ndq (nameBs ++ [0#8]) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hbyte_split) Entails.rfl) (by sep_perm))) ?_
    sym_steps
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsTo namePtr ndq ((nameBs ++ [0#8]).take stopIdx) ∗
            ptsToU8 (namePtr + BitVec.ofNat 64 stopIdx) ndq (nameBs ++ [0#8])[stopIdx] ∗
            ptsTo (namePtr + BitVec.ofNat 64 (stopIdx + 1)) ndq ((nameBs ++ [0#8]).drop (stopIdx + 1))) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hbyte_split.symm) Entails.rfl) (by sep_perm))) ?_
    sym_branch hnz_b
    · -- `name[stopIdx] != 0` (contained `'='`) -> return `NULL`
      sym_steps; sym_stack_free; sym_ret!
    · -- `name[stopIdx] == 0`: load `__environ`, see `NULL`, return `NULL`
      sym_steps; sym_stack_free; sym_ret!

/-! ## 4. `pthread_getattr_np` (`208 B`, non-main thread `stack != 0` path) -/

@[fn_spec "pthread_getattr_np"]
public theorem pthread_getattr_np_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (tPtr attrPtr : BitVec 64) (tdq : Dfrac)
    (detachState : BitVec 32) (stackPtr stackSize guardSize : BitVec 64)
    (hpl : pthreadGetattrNpPlacementOk pl)
    (hcode : ctx ⊢ pthreadGetattrNpCode pl) :
    AbiCallOk onExit (pl.symAddr "pthread_getattr_np") ctx
      (pthreadGetattrNpSpec tPtr attrPtr tdq detachState stackPtr stackSize guardSize) := by
  unfold pthreadGetattrNpPlacementOk at hpl; unfold pthreadGetattrNpCode at hcode
  rw [hpl]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [pthreadGetattrNpSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = tPtr ∧ rb0.x1 = attrPtr ∧ stackPtr ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 48 ∗
        ptsToU32 (tPtr + 0x28#64) tdq detachState ∗
        ptsToU64 (tPtr + 0x48#64) tdq stackPtr ∗
        ptsToU64 (tPtr + 0x50#64) tdq stackSize ∗
        ptsToU64 (tPtr + 0x58#64) tdq guardSize ∗
        ptsToUninit attrPtr 56))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hstk_nz⟩ => ?_)
  rw [← hx0, ← hx1]
  have hattr_sp : ptsToUninit rb0.x1 56 =
      ptsToUninit rb0.x1 16 ∗ ptsToUninit (rb0.x1 + 16#64) 16 ∗
      ptsToUninit (rb0.x1 + 32#64) 16 ∗ ptsToUninit (rb0.x1 + 48#64) 8 := by
    have h1 := ptsToUninit_split rb0.x1 16 40 (by omega)
    have h2 := ptsToUninit_split (rb0.x1 + 16#64) 16 24 (by omega)
    have h3 := ptsToUninit_split (rb0.x1 + 32#64) 16 8 (by omega)
    have ha2 : rb0.x1 + 16#64 + 16#64 = rb0.x1 + 32#64 := by bv_omega
    have ha3 : rb0.x1 + 32#64 + 16#64 = rb0.x1 + 48#64 := by bv_omega
    rw [ha2] at h2; rw [ha3] at h3; rw [h1, h2, h3]
  rw [hattr_sp]
  sym_stack_alloc 48
  sym_steps 8
  have hsp0 : ptsTo rb0.x1 .full (leBytes64 0#64 ++ leBytes64 0#64) =
      ptsToU64 rb0.x1 .full 0#64 ∗ ptsToU64 (rb0.x1 + 8#64) .full 0#64 := by
    rw [ptsTo_append (by simp [leBytes64])]; rfl
  have hsp16 : ptsTo (rb0.x1 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      ptsToU64 (rb0.x1 + 16#64) .full 0#64 ∗ ptsToU32 (rb0.x1 + 24#64) .full 0#32 ∗
      ptsToU32 (rb0.x1 + 28#64) .full 0#32 := by
    have h1 := ptsTo_append (addr := rb0.x1 + 16#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by simp [leBytes64])
    have hl8 : (leBytes64 0#64).length = 8 := rfl
    have ha1 : rb0.x1 + 16#64 + 8#64 = rb0.x1 + 24#64 := by bv_omega
    rw [hl8, ha1] at h1
    have h0 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
    have h2 := ptsTo_append (addr := rb0.x1 + 24#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by simp [leBytes32])
    have hl4 : (leBytes32 0#32).length = 4 := rfl
    have ha2 : rb0.x1 + 24#64 + 4#64 = rb0.x1 + 28#64 := by bv_omega
    rw [hl4, ha2] at h2
    change _ = ptsTo _ _ (leBytes64 0#64) ∗ ptsTo _ _ (leBytes32 0#32) ∗ ptsTo _ _ (leBytes32 0#32)
    rw [h1, h0, h2]
  have hsp32 : ptsTo (rb0.x1 + 32#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      ptsToU64 (rb0.x1 + 32#64) .full 0#64 ∗ ptsToU64 (rb0.x1 + 40#64) .full 0#64 := by
    have h := ptsTo_append (addr := rb0.x1 + 32#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by simp [leBytes64])
    have hl : (leBytes64 0#64).length = 8 := rfl
    have ha : rb0.x1 + 32#64 + 8#64 = rb0.x1 + 40#64 := by bv_omega
    rw [hl, ha] at h; exact h
  rw [hsp0, hsp16, hsp32]
  sym_steps
  sym_branch hstk0
  · exfalso; exact hstk_nz (by simpa using hstk0)
  · sym_steps
    have hcset : BitVec.truncate 32
        (if detachState.sle (BitVec.truncate 32 2#64) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
        (if (2#32 : BitVec 32).slt detachState then 1#32 else 0#32) := by
      bv_solve
    rw [hcset]
    sym_stack_free
    sym_ret!

/-! ## 5. General `__strchrnul` (any `c : BitVec 8`) & Non-Null `getenv` -/

public instance instSepPersistentMuslEnvStringsPtsTo_discarded
    (entries : List (BitVec 64 × List (BitVec 8))) :
    SepPersistent (muslEnvStringsPtsTo .discarded entries) := by
  induction entries with
  | nil => exact inferInstanceAs (SepPersistent emp)
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    change SepPersistent (⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo p .discarded (s ++ [0#8]) ∗ muslEnvStringsPtsTo .discarded tl)
    infer_instance

public instance instSepPersistentMuslEnvArrayPtsTo_discarded
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8))) :
    SepPersistent (muslEnvArrayPtsTo envp .discarded .discarded entries) := by
  unfold muslEnvArrayPtsTo
  infer_instance

public theorem strchrnulParamIdx_le (bs : List (BitVec 8)) (c : BitVec 8) :
    strchrnulParamIdx bs c ≤ bs.length := by
  induction bs with
  | nil => simp [strchrnulParamIdx]
  | cons b rest ih =>
    simp only [strchrnulParamIdx, List.length_cons]
    split <;> omega

public theorem strchrnulParamIdx_of_not_mem {bs : List (BitVec 8)} {c : BitVec 8}
    (h0 : 0#8 ∉ bs) (hc : c ∉ bs) :
    strchrnulParamIdx bs c = bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.mem_cons, not_or] at h0 hc
    simp only [strchrnulParamIdx, List.length_cons]
    rw [ite_eq_right (by rintro (rfl | rfl); exact h0.1 rfl; exact hc.1 rfl), ih h0.2 hc.2]
    omega

public theorem strchrnulParamIdx_lt_iff {bs : List (BitVec 8)} {c : BitVec 8}
    (h0 : 0#8 ∉ bs) :
    strchrnulParamIdx bs c < bs.length ↔ c ∈ bs := by
  induction bs with
  | nil => simp [strchrnulParamIdx]
  | cons b rest ih =>
    simp only [List.mem_cons, not_or] at h0
    simp only [strchrnulParamIdx, List.length_cons, List.mem_cons]
    by_cases hbc : b = c
    · subst hbc
      rw [ite_eq_left (Or.inr rfl)]
      simp
    · rw [ite_eq_right (by rintro (rfl | rfl); exact h0.1 rfl; exact hbc rfl)]
      constructor
      · intro h; exact Or.inr ((ih h0.2).mp (by omega))
      · rintro (rfl | hm)
        · exact absurd rfl hbc
        · have := (ih h0.2).mpr hm; omega

public theorem strchrnulParamIdx_getElem_lt {bs : List (BitVec 8)} {c : BitVec 8} {j : Nat}
    (hj : j < strchrnulParamIdx bs c) :
    bs[j]'(by have := strchrnulParamIdx_le bs c; omega) ≠ 0#8 ∧
    bs[j]'(by have := strchrnulParamIdx_le bs c; omega) ≠ c := by
  induction bs generalizing j with
  | nil => simp [strchrnulParamIdx] at hj
  | cons b rest ih =>
    simp only [strchrnulParamIdx] at hj
    split at hj
    · omega
    · rename_i hne
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact ⟨fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih (by omega)

public theorem strchrnulParamIdx_getElem_eq (bs pad : List (BitVec 8)) (c : BitVec 8) :
    (bs ++ [0#8] ++ pad)[strchrnulParamIdx bs c]'(by have := strchrnulParamIdx_le bs c; simp; omega) = 0#8 ∨
    (bs ++ [0#8] ++ pad)[strchrnulParamIdx bs c]'(by have := strchrnulParamIdx_le bs c; simp; omega) = c := by
  induction bs with
  | nil => simp [strchrnulParamIdx]
  | cons b rest ih =>
    simp only [strchrnulParamIdx]
    split
    · rename_i h; simpa using h
    · have hadd : 1 + strchrnulParamIdx rest c = strchrnulParamIdx rest c + 1 := by omega
      simpa only [List.cons_append, hadd, List.getElem_cons_succ] using ih

public theorem muslEnvLookupVal_eq_none_iff (name : List (BitVec 8))
    (entries : List (BitVec 64 × List (BitVec 8))) :
    muslEnvLookupVal name entries = none → muslEnvLookup name entries = 0#64 := by
  intro h; simp [muslEnvLookup, h]

public theorem muslEnvLookupVal_some_addr (name : List (BitVec 8))
    (entries : List (BitVec 64 × List (BitVec 8)))
    {vp : BitVec 64} {vb : List (BitVec 8)}
    (h : muslEnvLookupVal name entries = some (vp, vb)) :
    muslEnvLookup name entries = vp := by
  simp [muslEnvLookup, h]

/-- Extract the matched value C-string `ptsTo vp dq (vb ++ [0#8])` from `muslEnvStringsPtsTo`
    along with a frame `R` that restores `muslEnvStringsPtsTo` unchanged. -/
public theorem muslEnvStringsPtsTo_extract (dq : Dfrac) (name : List (BitVec 8))
    (entries : List (BitVec 64 × List (BitVec 8)))
    {vp : BitVec 64} {vb : List (BitVec 8)}
    (h : muslEnvLookupVal name entries = some (vp, vb)) :
    ∃ R : SepProp,
      (muslEnvStringsPtsTo dq entries ⊢
        ⌜vp ≠ 0#64 ∧ 0#8 ∉ vb ∧ vp.toNat + vb.length + 1 ≤ 2 ^ 64⌝ ∗
        ptsTo vp dq (vb ++ [0#8]) ∗ R) ∧
      (ptsTo vp dq (vb ++ [0#8]) ∗ R ⊢ muslEnvStringsPtsTo dq entries) := by
  induction entries with
  | nil => simp [muslEnvLookupVal] at h
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [muslEnvLookupVal] at h
    split at h
    · rename_i hmatch
      rcases hmatch with ⟨_, heq⟩
      injection h with hpair
      have hvp : vp = p + BitVec.ofNat 64 (name.length + 1) := (Prod.mk.inj hpair).1.symm
      have hvb : vb = s.drop (name.length + 1) := (Prod.mk.inj hpair).2.symm
      have hlt : name.length < s.length := by
        cases hget : s[name.length]? with
        | none => rw [hget] at heq; cases heq
        | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
      have hs_split : s ++ [0#8] = s.take (name.length + 1) ++ (vb ++ [0#8]) := by
        rw [hvb, ← List.append_assoc, List.take_append_drop]
      have htake_len : (s.take (name.length + 1)).length = name.length + 1 :=
        List.length_take_of_le (by omega)
      refine ⟨⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
        ptsTo p dq (s.take (name.length + 1)) ∗ muslEnvStringsPtsTo dq tl, ?_, ?_⟩
      · change ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
          ptsTo p dq (s ++ [0#8]) ∗ muslEnvStringsPtsTo dq tl ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢
            ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
            (ptsTo p dq (s ++ [0#8]) ∗ muslEnvStringsPtsTo dq tl))
          (pure_sepConj_elim_left fun ⟨hp_nz, hs_nul, hp_bd⟩ => ?_)
        have hlen_sum : (s.take (name.length + 1)).length + (vb ++ [0#8]).length ≤ 2 ^ 64 := by
          rw [← List.length_append, ← hs_split]; simp; omega
        have hpts_eq : ptsTo p dq (s ++ [0#8]) =
            ptsTo p dq (s.take (name.length + 1)) ∗ ptsTo vp dq (vb ++ [0#8]) := by
          rw [hs_split, ptsTo_append hlen_sum, htake_len, hvp]
        have hvp_toNat : vp.toNat = p.toNat + (name.length + 1) := by
          rw [hvp, BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hvp_nz : vp ≠ 0#64 := fun hz => by
          have h0 : vp.toNat = 0 := by rw [hz]; rfl
          have hp0 : p.toNat ≠ 0 := fun h' => hp_nz (BitVec.eq_of_toNat_eq (by simpa using h'))
          omega
        have hvb_nul : 0#8 ∉ vb := fun hm => hs_nul (by rw [hvb] at hm; exact List.mem_of_mem_drop hm)
        have hvb_bd : vp.toNat + vb.length + 1 ≤ 2 ^ 64 := by
          rw [hvp_toNat, hvb, List.length_drop]; omega
        rw [hpts_eq]
        refine Entails.trans (by sep_perm : _ ⊢
            emp ∗ ptsTo vp dq (vb ++ [0#8]) ∗
            emp ∗ ptsTo p dq (s.take (name.length + 1)) ∗ muslEnvStringsPtsTo dq tl)
          (sepConj_mono (pure_intro ⟨hvp_nz, hvb_nul, hvb_bd⟩)
            (sepConj_mono Entails.rfl
              (sepConj_mono (pure_intro ⟨hp_nz, hs_nul, hp_bd⟩) Entails.rfl)))
      · change _ ⊢ ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
          ptsTo p dq (s ++ [0#8]) ∗ muslEnvStringsPtsTo dq tl
        refine Entails.trans (by sep_perm : _ ⊢
            ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
            (ptsTo p dq (s.take (name.length + 1)) ∗ ptsTo vp dq (vb ++ [0#8]) ∗ muslEnvStringsPtsTo dq tl))
          (pure_sepConj_elim_left fun ⟨hp_nz, hs_nul, hp_bd⟩ => ?_)
        have hlen_sum : (s.take (name.length + 1)).length + (vb ++ [0#8]).length ≤ 2 ^ 64 := by
          rw [← List.length_append, ← hs_split]; simp; omega
        have hpts_eq : ptsTo p dq (s.take (name.length + 1)) ∗ ptsTo vp dq (vb ++ [0#8]) =
            ptsTo p dq (s ++ [0#8]) := by
          rw [hs_split, ptsTo_append hlen_sum, htake_len, hvp]
        refine Entails.trans (by sep_perm : _ ⊢
            emp ∗ (ptsTo p dq (s.take (name.length + 1)) ∗ ptsTo vp dq (vb ++ [0#8])) ∗
            muslEnvStringsPtsTo dq tl)
          (sepConj_mono (pure_intro ⟨hp_nz, hs_nul, hp_bd⟩)
            (sepConj_mono (Entails.of_eq hpts_eq) Entails.rfl))
    · obtain ⟨R, hfwd, hbwd⟩ := ih h
      refine ⟨⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
        ptsTo p dq (s ++ [0#8]) ∗ R, ?_, ?_⟩
      · unfold muslEnvStringsPtsTo
        exact Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hfwd)) (by sep_perm)
      · unfold muslEnvStringsPtsTo
        exact Entails.trans (by sep_perm : _ ⊢
            ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
            ptsTo p dq (s ++ [0#8]) ∗ (ptsTo vp dq (vb ++ [0#8]) ∗ R))
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hbwd))

private theorem repeatByte64_mul_extract (c : BitVec 8) (k : Nat) (hk : k < 8) :
    (BitVec.zeroExtend 64 c * 0x0101010101010101#64).extractLsb' (8 * k) 8 = c := by
  match k, hk with
  | 0, _ => bv_solve
  | 1, _ => bv_solve
  | 2, _ => bv_solve
  | 3, _ => bv_solve
  | 4, _ => bv_solve
  | 5, _ => bv_solve
  | 6, _ => bv_solve
  | 7, _ => bv_solve

private theorem swar_or_zero_split (w k : BitVec 64)
    (h : ((((w + 0xfefefefefefefeff#64) &&& ~~~w) |||
           (((w ^^^ k) + 0xfefefefefefefeff#64) &&& ~~~(w ^^^ k))) &&&
          0x8080808080808080#64) = 0#64) :
    VerifiedLibraries.MuslRust.Pure.mycroftZeroMask w = 0#64 ∧
    VerifiedLibraries.MuslRust.Pure.mycroftZeroMask (w ^^^ k) = 0#64 := by
  unfold VerifiedLibraries.MuslRust.Pure.mycroftZeroMask
  bv_solve

private theorem extract_xor_ne_zero {w k : BitVec 64} {c : BitVec 8} {j : Nat}
    (hk : k.extractLsb' (8 * j) 8 = c)
    (hne : (w ^^^ k).extractLsb' (8 * j) 8 ≠ 0#8) :
    w.extractLsb' (8 * j) 8 ≠ c := by
  intro heq
  apply hne
  have h1 : (w ^^^ k).extractLsb' (8 * j) 8 =
      w.extractLsb' (8 * j) 8 ^^^ k.extractLsb' (8 * j) 8 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [BitVec.getElem_extractLsb', BitVec.getElem_xor]
  rw [h1, heq, hk]; bv_solve

/-- General nonzero-character proof for `__strchrnul(s, c)` (`c ≠ 0#8`, `stackNeed := 32`,
    no callees), handling unaligned prefix, 8-byte SWAR loop, and byte tail. -/
private theorem reaches_mono_pre_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R1 R2 : SepProp} {post : BitVec 64 → SepProp}
    (hperm : R1 ⊢ R2)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ R2) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R1) post :=
  Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hperm)) h

public theorem strchrnul_param_nonzero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sPtr : BitVec 64) (sdq : Dfrac) (c : BitVec 8) (s pad : List (BitVec 8))
    (hpl : strchrnulParamPlacementOk pl)
    (hcode : ctx ⊢ strchrnulParamCode pl) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulParamNonzeroSpec sPtr sdq c s pad) := by
  obtain ⟨hsym, _⟩ := hpl
  unfold strchrnulParamCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [strchrnulParamNonzeroSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = sPtr ∧ rb0.x1.truncate 8 = c ∧ c ≠ 0#8 ∧ 0#8 ∉ s ∧
        sPtr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 ∧
        (7 ≤ pad.length ∨ (sPtr.toNat + s.length + 1 + pad.length) % 8 = 0)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32 ∗ ptsTo sPtr sdq (s ++ [0#8] ++ pad)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hc_nz, hs_nul, hbd, hpad⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  have hc_and : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64) =
      BitVec.zeroExtend 32 c := by
    rw [← hx1]; bv_solve
  sym_branch hnz
  · let full : List (BitVec 8) := s ++ [0#8] ++ pad
    let targetIdx : Nat := strchrnulParamIdx s c
    have htarget_le : targetIdx ≤ s.length := strchrnulParamIdx_le s c
    have hfull_len : full.length = s.length + 1 + pad.length := by simp [full]; omega
    have hfull_bd : sPtr.toNat + full.length ≤ 2 ^ 64 := by omega
    let stackSaved : SepProp :=
      StackBelow (rb0.sp - 32#64) 0 ∗
      ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
      ptsToUninit (rb0.sp - 32#64 + 16#64 + 8#64) 8
    -- Epilogue at `+0x40`
    have hep : ∀ (rb : MachineRegs),
        rb.x19 = sPtr + BitVec.ofNat 64 targetIdx →
        rb.sp = rb0.sp - 32#64 →
        CalleeSavedPreserved rb0 { rb with x19 := rb0.x19, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr strchrnulAtom.id + 0x40#64)
          (ctx ∗ regsOwn rb ∗ stackSaved ∗ ptsTo sPtr sdq full)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
            ⌜rb'.x0 = sPtr + BitVec.ofNat 64 targetIdx⌝ ∗ ptsTo sPtr sdq full) := by
      intro rb hx19 hsp_e hcs_e
      have hsp_al : rb.sp.toNat % 16 = 0 := by rw [hsp_e]; bv_omega
      dsimp only [stackSaved]
      rw [← hsp_e]; sym_steps; rw [hsp_e, hx19]
      sym_stack_free; sym_ret!
    -- Tail byte loop at `+0x94`
    have htail : ∀ (rem idx : Nat) (rb : MachineRegs),
        idx + rem = targetIdx →
        rb.x19 = sPtr + BitVec.ofNat 64 idx →
        rb.x1.truncate 32 = BitVec.zeroExtend 32 c →
        rb.sp = rb0.sp - 32#64 →
        CalleeSavedPreserved rb0 { rb with x19 := rb0.x19, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr strchrnulAtom.id + 0x94#64)
          (ctx ∗ regsOwn rb ∗ stackSaved ∗ ptsTo sPtr sdq full)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
            ⌜rb'.x0 = sPtr + BitVec.ofNat 64 targetIdx⌝ ∗ ptsTo sPtr sdq full) := by
      intro rem
      refine Nat.strongRecOn (motive := fun rem => ∀ (idx : Nat) (rb : MachineRegs),
        idx + rem = targetIdx → rb.x19 = sPtr + BitVec.ofNat 64 idx →
        rb.x1.truncate 32 = BitVec.zeroExtend 32 c → rb.sp = rb0.sp - 32#64 →
        CalleeSavedPreserved rb0 { rb with x19 := rb0.x19, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr strchrnulAtom.id + 0x94#64)
          (ctx ∗ regsOwn rb ∗ stackSaved ∗ ptsTo sPtr sdq full)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
            ⌜rb'.x0 = sPtr + BitVec.ofNat 64 targetIdx⌝ ∗ ptsTo sPtr sdq full)) rem ?_
      intro rem ih idx rb hsum hx19 hx1_r hsp_r hcs_r
      have hlt : idx < full.length := by omega
      have hfoc := ptsTo_focus_byte_eq sPtr sdq full idx hlt
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsTo sPtr sdq full ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hfoc) Entails.rfl) (by sep_perm))) ?_
      rw [← hx19]; sym_steps 2; rw [hx19]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToU8 (sPtr + BitVec.ofNat 64 idx) sdq full[idx] ∗
              PtsToFocusedRest sPtr sdq full idx 1) ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hfoc.symm) Entails.rfl) (by sep_perm))) ?_
      sym_branch hcbz
      · cases rem with
        | zero =>
          have hidx_eq : idx = targetIdx := by omega
          subst hidx_eq
          refine Reaches.mono_pre
            (by apply sepConj_mono Entails.rfl; apply sepConj_mono Entails.rfl; sep_perm)
            (hep { rb with
              x0 := BitVec.zeroExtend 64 (full[targetIdx]'hlt),
              x19 := sPtr + BitVec.ofNat 64 targetIdx,
              pstate := subPState (BitVec.zeroExtend 32 (full[targetIdx]'hlt)) (BitVec.truncate 32 rb.x1) }
              rfl hsp_r (by cases hcs_r; constructor <;> assumption))
        | succ rem' =>
          exfalso
          have hne_both := strchrnulParamIdx_getElem_lt (c := c) (by omega : idx < targetIdx)
          have hfull_eq : full[idx] = s[idx]'(by omega) := by
            simp only [full, List.append_assoc, List.getElem_append_left (by omega : idx < s.length)]
          have h1 : BitVec.zeroExtend 64 full[idx] = 0#64 := by simpa using hcbz
          exact hne_both.1 (hfull_eq ▸ by bv_solve)
      · sym_branch hne
        · cases rem with
          | zero =>
            exfalso
            have hidx_eq : idx = targetIdx := by omega
            subst hidx_eq
            have h0c := strchrnulParamIdx_getElem_eq s pad c
            have hnot0 : full[targetIdx] ≠ 0#8 := fun h0 =>
              absurd (by rw [h0]; rfl : BitVec.zeroExtend 64 full[targetIdx] = 0#64)
                (by simpa using hcbz)
            have hnotc : full[targetIdx] ≠ c := fun hc_eq =>
              absurd (by rw [hc_eq, hx1_r]; bv_solve :
                  BitVec.truncate 32 (BitVec.zeroExtend 64 full[targetIdx]) = rb.x1.truncate 32)
                (by simpa [subPState] using hne)
            rcases h0c with h0 | hce
            · exact hnot0 h0
            · exact hnotc hce
          | succ rem' =>
            sym_steps 1
            refine reaches_mono_pre_regs (by sep_perm)
              (ih rem' (by omega) (idx + 1) _ (by omega) rfl hx1_r hsp_r
                (by cases hcs_r; constructor <;> assumption))
        · cases rem with
          | zero =>
            have hidx_eq : idx = targetIdx := by omega
            subst hidx_eq
            sym_steps 1
            refine reaches_mono_pre_regs (by sep_perm)
              (hep _ rfl hsp_r (by cases hcs_r; constructor <;> assumption))
          | succ rem' =>
            exfalso
            have hne_both := strchrnulParamIdx_getElem_lt (c := c) (by omega : idx < targetIdx)
            have hfull_eq : full[idx] = s[idx]'(by omega) := by
              simp only [full, List.append_assoc, List.getElem_append_left (by omega : idx < s.length)]
            have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 full[idx]) = BitVec.zeroExtend 32 c := by
              rw [← hx1_r]; simpa [subPState] using hne
            exact hne_both.2 (hfull_eq ▸ by bv_solve)
    -- Aligned SWAR loop at `+0x64`
    have hswar : ∀ (rem : Nat), ∀ (idx : Nat) (rb : MachineRegs),
        idx + rem = targetIdx →
        (sPtr + BitVec.ofNat 64 idx).toNat % 8 = 0 →
        rb.x19 = sPtr + BitVec.ofNat 64 idx →
        rb.x1.truncate 32 = BitVec.zeroExtend 32 c →
        rb.x3 = 0xfefefefefefefeff#64 →
        rb.x6 = BitVec.zeroExtend 64 c * 0x0101010101010101#64 →
        rb.sp = rb0.sp - 32#64 →
        CalleeSavedPreserved rb0 { rb with x19 := rb0.x19, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr strchrnulAtom.id + 0x64#64)
          (ctx ∗ regsOwn rb ∗ stackSaved ∗ ptsTo sPtr sdq full)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
            ⌜rb'.x0 = sPtr + BitVec.ofNat 64 targetIdx⌝ ∗ ptsTo sPtr sdq full) := by
      intro rem
      refine Nat.strongRecOn (motive := fun rem => ∀ (idx : Nat) (rb : MachineRegs),
        idx + rem = targetIdx → (sPtr + BitVec.ofNat 64 idx).toNat % 8 = 0 →
        rb.x19 = sPtr + BitVec.ofNat 64 idx → rb.x1.truncate 32 = BitVec.zeroExtend 32 c →
        rb.x3 = 0xfefefefefefefeff#64 → rb.x6 = BitVec.zeroExtend 64 c * 0x0101010101010101#64 →
        rb.sp = rb0.sp - 32#64 →
        CalleeSavedPreserved rb0 { rb with x19 := rb0.x19, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr strchrnulAtom.id + 0x64#64)
          (ctx ∗ regsOwn rb ∗ stackSaved ∗ ptsTo sPtr sdq full)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
            ⌜rb'.x0 = sPtr + BitVec.ofNat 64 targetIdx⌝ ∗ ptsTo sPtr sdq full)) rem ?_
      intro rem ih idx rb hsum halign hx19 hx1_r hx3_r hx6_r hsp_r hcs_r
      have hidx8 : idx + 8 ≤ full.length := by
        rcases hpad with hpad7 | hmod8
        · omega
        · have hcur_toNat : (sPtr + BitVec.ofNat 64 idx).toNat = sPtr.toNat + idx := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          rw [hcur_toNat] at halign; omega
      have hfoc := ptsTo_focus_u64_eq sPtr sdq full idx hidx8
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsTo sPtr sdq full ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hfoc) Entails.rfl) (by sep_perm))) ?_
      rw [← hx19]; sym_steps 8; rw [hx19]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (sPtr + BitVec.ofNat 64 idx) sdq (word64OfBytesLE full idx) ∗
              PtsToFocusedRest sPtr sdq full idx 8) ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hfoc.symm) Entails.rfl) (by sep_perm))) ?_
      sym_branch hhit
      · refine reaches_mono_pre_regs (by sep_perm)
          (htail rem idx _ hsum rfl hx1_r hsp_r (by cases hcs_r; constructor <;> assumption))
      · have hzero :
            ((((word64OfBytesLE full idx + 0xfefefefefefefeff#64) &&& ~~~word64OfBytesLE full idx) |||
              (((word64OfBytesLE full idx ^^^ (BitVec.zeroExtend 64 c * 0x0101010101010101#64)) +
                0xfefefefefefefeff#64) &&&
                ~~~(word64OfBytesLE full idx ^^^ (BitVec.zeroExtend 64 c * 0x0101010101010101#64)))) &&&
             0x8080808080808080#64) = 0#64 := by
          rw [hx3_r, hx6_r] at hhit; simpa [logicalPState] using hhit
        obtain ⟨hmy0, hmyc⟩ := swar_or_zero_split (word64OfBytesLE full idx)
          (BitVec.zeroExtend 64 c * 0x0101010101010101#64) hzero
        have hno_in_8 : ∀ k (hk : k < 8), full[idx + k]'(by omega) ≠ 0#8 ∧ full[idx + k]'(by omega) ≠ c := by
          intro k hk
          have h0 := (VerifiedLibraries.MuslRust.Pure.mycroftZeroMask_eq_zero_iff _).mp hmy0 k hk
          have hc' := (VerifiedLibraries.MuslRust.Pure.mycroftZeroMask_eq_zero_iff _).mp hmyc k hk
          have hex := VerifiedLibraries.MuslRust.Pure.word64OfBytesLE_extract_byte hidx8 hk
          have hne_c := extract_xor_ne_zero (repeatByte64_mul_extract c k hk) hc'
          exact ⟨by rwa [← hex], by rwa [← hex]⟩
        have hge8 : 8 ≤ rem := Classical.byContradiction fun hlt8 => by
          have h0c := strchrnulParamIdx_getElem_eq s pad c
          have hne := hno_in_8 rem (by omega)
          rcases h0c with h0 | hce
          · exact hne.1 (by simpa only [full, hsum] using h0)
          · exact hne.2 (by simpa only [full, hsum] using hce)
        sym_steps 2
        have ha8 : sPtr + BitVec.ofNat 64 idx + 8#64 = sPtr + BitVec.ofNat 64 (idx + 8) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have halign8 : (sPtr + BitVec.ofNat 64 (idx + 8)).toNat % 8 = 0 := by
          rw [← ha8, BitVec.toNat_add, BitVec.toNat_ofNat]
          have hcur_toNat : (sPtr + BitVec.ofNat 64 idx).toNat = sPtr.toNat + idx := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          rw [hcur_toNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
          rw [hcur_toNat] at halign
          have h8m : 8 % 2 ^ 64 = 8 := by decide
          rw [h8m]; omega
        refine reaches_mono_pre_regs (by sep_perm)
          (ih (rem - 8) (by omega) (idx + 8) _ (by omega) halign8 rfl hx1_r hx3_r hx6_r hsp_r
            (by cases hcs_r; constructor <;> assumption))
    -- Unaligned prefix byte loop at `+0x28`
    have hpre : ∀ (rem idx : Nat) (rb : MachineRegs),
        idx + rem = targetIdx →
        rb.x19 = sPtr + BitVec.ofNat 64 idx →
        rb.x1.truncate 32 = BitVec.zeroExtend 32 c →
        rb.sp = rb0.sp - 32#64 →
        CalleeSavedPreserved rb0 { rb with x19 := rb0.x19, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr strchrnulAtom.id + 0x28#64)
          (ctx ∗ regsOwn rb ∗ stackSaved ∗ ptsTo sPtr sdq full)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
            ⌜rb'.x0 = sPtr + BitVec.ofNat 64 targetIdx⌝ ∗ ptsTo sPtr sdq full) := by
      intro rem
      refine Nat.strongRecOn (motive := fun rem => ∀ (idx : Nat) (rb : MachineRegs),
        idx + rem = targetIdx → rb.x19 = sPtr + BitVec.ofNat 64 idx →
        rb.x1.truncate 32 = BitVec.zeroExtend 32 c → rb.sp = rb0.sp - 32#64 →
        CalleeSavedPreserved rb0 { rb with x19 := rb0.x19, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr strchrnulAtom.id + 0x28#64)
          (ctx ∗ regsOwn rb ∗ stackSaved ∗ ptsTo sPtr sdq full)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
            ⌜rb'.x0 = sPtr + BitVec.ofNat 64 targetIdx⌝ ∗ ptsTo sPtr sdq full)) rem ?_
      intro rem ih idx rb hsum hx19 hx1_r hsp_r hcs_r
      sym_steps 1
      sym_branch haligned
      · have hmod8 : (sPtr + BitVec.ofNat 64 idx).toNat % 8 = 0 := by
          rw [hx19] at haligned
          have h1 : (sPtr + BitVec.ofNat 64 idx) &&& 7#64 = 0#64 := by simpa [logicalPState] using haligned
          have hgen : ∀ x : BitVec 64, x &&& 7#64 = 0#64 → x.toNat % 8 = 0 := by
            intro x hx
            have h : x.toNat &&& 7 = 0 := by simpa [BitVec.toNat_and] using congrArg BitVec.toNat hx
            have hmod : x.toNat % 2 ^ 3 = x.toNat &&& (2 ^ 3 - 1) := (Nat.and_two_pow_sub_one_eq_mod x.toNat 3).symm
            simp only [show (2 : Nat) ^ 3 = 8 from rfl, show (8 : Nat) - 1 = 7 from rfl] at hmod
            omega
          exact hgen _ h1
        sym_steps 5
        refine reaches_mono_pre_regs (by sep_perm)
          (hswar rem idx _ hsum hmod8 hx19 hx1_r rfl
            (by
              dsimp only; congr 1
              have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0x00000000ffffffff#64 := by decide
              have hbit : rb.x1.getLsbD 31 = false := by
                have h31 := congrArg (fun v : BitVec 32 => v.getLsbD 31) hx1_r
                simp [BitVec.truncate, BitVec.zeroExtend] at h31
                exact h31
              have hlo : rb.x1 &&& 0x00000000ffffffff#64 = BitVec.zeroExtend 64 c := by
                have h32 : rb.x1.truncate 32 = BitVec.zeroExtend 32 c := hx1_r
                bv_solve
              rw [hmask, hbit]; simp [hlo])
            hsp_r (by cases hcs_r; constructor <;> assumption))
      · have hlt : idx < full.length := by omega
        have hfoc := ptsTo_focus_byte_eq sPtr sdq full idx hlt
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢ ptsTo sPtr sdq full ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hfoc) Entails.rfl) (by sep_perm))) ?_
        rw [← hx19]; sym_steps 2; rw [hx19]
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢
              (ptsToU8 (sPtr + BitVec.ofNat 64 idx) sdq full[idx] ∗
                PtsToFocusedRest sPtr sdq full idx 1) ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq hfoc.symm) Entails.rfl) (by sep_perm))) ?_
        sym_branch hcbz
        · cases rem with
          | zero =>
            have hidx_eq : idx = targetIdx := by omega
            subst hidx_eq
            refine reaches_mono_pre_regs (by sep_perm)
              (hep _ rfl hsp_r (by cases hcs_r; constructor <;> assumption))
          | succ rem' =>
            exfalso
            have hne_both := strchrnulParamIdx_getElem_lt (c := c) (by omega : idx < targetIdx)
            have hfull_eq : full[idx] = s[idx]'(by omega) := by
              simp only [full, List.append_assoc, List.getElem_append_left (by omega : idx < s.length)]
            have h1 : BitVec.zeroExtend 64 full[idx] = 0#64 := by simpa using hcbz
            exact hne_both.1 (hfull_eq ▸ by bv_solve)
        · sym_branch hne
          · cases rem with
            | zero =>
              exfalso
              have hidx_eq : idx = targetIdx := by omega
              subst hidx_eq
              have h0c := strchrnulParamIdx_getElem_eq s pad c
              have hnot0 : full[targetIdx] ≠ 0#8 := fun h0 =>
                absurd (by rw [h0]; rfl : BitVec.zeroExtend 64 full[targetIdx] = 0#64)
                  (by simpa using hcbz)
              have hnotc : full[targetIdx] ≠ c := fun hc_eq =>
                absurd (by rw [hc_eq, hx1_r]; bv_solve :
                    BitVec.truncate 32 (BitVec.zeroExtend 64 full[targetIdx]) = rb.x1.truncate 32)
                  (by simpa [subPState] using hne)
              rcases h0c with h0 | hce
              · exact hnot0 h0
              · exact hnotc hce
            | succ rem' =>
              sym_steps 1
              refine reaches_mono_pre_regs (by sep_perm)
                (ih rem' (by omega) (idx + 1) _ (by omega) rfl hx1_r hsp_r
                  (by cases hcs_r; constructor <;> assumption))
          · cases rem with
            | zero =>
              have hidx_eq : idx = targetIdx := by omega
              subst hidx_eq
              refine reaches_mono_pre_regs (by sep_perm)
                (hep _ rfl hsp_r (by cases hcs_r; constructor <;> assumption))
            | succ rem' =>
              exfalso
              have hne_both := strchrnulParamIdx_getElem_lt (c := c) (by omega : idx < targetIdx)
              have hfull_eq : full[idx] = s[idx]'(by omega) := by
                simp only [full, List.append_assoc, List.getElem_append_left (by omega : idx < s.length)]
              have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 full[idx]) = BitVec.zeroExtend 32 c := by
                rw [← hx1_r]; simpa [subPState] using hne
              exact hne_both.2 (hfull_eq ▸ by bv_solve)
    refine reaches_mono_pre_regs (by dsimp only [stackSaved, full]; sep_perm)
      (hpre targetIdx 0 _ (by omega) (by dsimp only; rw [hx0]; bv_omega)
        (by dsimp only; rw [← hx1]; bv_solve) rfl (by constructor <;> rfl))
  · exfalso
    have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64) = 0#32 := by
      simpa using hnz
    rw [hc_and] at h1; apply hc_nz; bv_solve

/-- General `__strchrnul(s, c)` proof covering both `c = 0#8` (delegating to `strlen`)
    and `c ≠ 0#8` (SWAR scan). -/
public theorem strchrnul_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (strlenStack : Nat) (sPtr : BitVec 64) (sdq : Dfrac) (c : BitVec 8) (s pad : List (BitVec 8))
    (hpl : strchrnulParamPlacementOk pl)
    (hcode : ctx ⊢ strchrnulParamCode pl)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      { stackNeed := strlenStack
        pre := fun rb => ⌜rb.x0 = sPtr⌝ ∗ ptsTo sPtr sdq (s ++ [0#8] ++ pad)
        post := fun _ rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ptsTo sPtr sdq (s ++ [0#8] ++ pad) }) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulParamSpec strlenStack sPtr sdq c s pad) := by
  by_cases hc : c = 0#8
  · subst hc
    obtain ⟨hsym, hven18⟩ := hpl
    unfold strchrnulParamCode at hcode; rw [hsym]
    apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [strchrnulParamSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb0.x0 = sPtr ∧ rb0.x1.truncate 8 = 0#8 ∧ 0#8 ∉ s ∧
          sPtr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 ∧
          (0#8 = 0#8 ∨ 7 ≤ pad.length ∨ (sPtr.toNat + s.length + 1 + pad.length) % 8 = 0)⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + strlenStack) ∗
          ptsTo sPtr sdq (s ++ [0#8] ++ pad)))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hs_nul, _, _⟩ => ?_)
    sym_stack_alloc 32; sym_steps
    sym_branch hnz
    · exfalso
      have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64) ≠ 0#32 := by
        simpa using hnz
      have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64) = 0#32 := by
        have : rb0.x1.truncate 8 = 0#8 := hx1; bv_solve
      exact h1 h2
    · sym_call (hstrlen)
      apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 s.length) (by sep_frame)
      intro hlen; sym_steps
      rw [hlen, hx0, strchrnulParamIdx_of_not_mem hs_nul hs_nul]
      sym_stack_free; sym_ret!
  · have hnz_ok := strchrnul_param_nonzero_sym_ok (onExit := onExit) sPtr sdq c s pad hpl hcode
    apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [strchrnulParamSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb0.x0 = sPtr ∧ rb0.x1.truncate 8 = c ∧ 0#8 ∉ s ∧
          sPtr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 ∧
          (c = 0#8 ∨ 7 ≤ pad.length ∨ (sPtr.toNat + s.length + 1 + pad.length) % 8 = 0)⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + strlenStack) ∗
          ptsTo sPtr sdq (s ++ [0#8] ++ pad)))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hs_nul, hbd, hpad_or⟩ => ?_)
    have hpad : 7 ≤ pad.length ∨ (sPtr.toNat + s.length + 1 + pad.length) % 8 = 0 :=
      hpad_or.resolve_left hc
    have hcall := AbiCallOk.def_iff.mp hnz_ok rb0 (32 + strlenStack) hsp (by dsimp only [strchrnulParamNonzeroSpec]; omega)
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + strlenStack) ∗
          (emp ∗ ptsTo sPtr sdq (s ++ [0#8] ++ pad)))
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono (pure_intro ⟨hx0, hx1, hc, hs_nul, hbd, hpad⟩) Entails.rfl)))))
      hcall

/-- General musl 1.2.5 `getenv(name)` proof supporting both `__environ == NULL` and arbitrary
    non-null `__environ` arrays (`entries`), parameterized over `__strchrnul` and `strncmp`. -/
public theorem getenv_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (subStack : Nat) (namePtr : BitVec 64)
    (ndq edq dqArr dqStr : Dfrac) (nameBs namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (hpl : getenvParamPlacementOk pl)
    (hcode : ctx ⊢ getenvParamCode pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "__environ" false))
    (hstrchrnul : AbiCallOk onExit (pl.symAddr "__strchrnul") ctx
      { stackNeed := subStack
        pre := fun rb =>
          ⌜rb.x0 = namePtr ∧ rb.x1.truncate 8 = 0x3d#8⌝ ∗
          ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad)
        post := fun _ rb' =>
          ⌜rb'.x0 = namePtr + BitVec.ofNat 64 (strchrnulParamIdx nameBs 0x3d#8)⌝ ∗
          ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) })
    (hstrncmp : ∀ (p : BitVec 64) (s : List (BitVec 8)),
      0#8 ∉ s → p.toNat + s.length + 1 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "strncmp") ctx
        { stackNeed := subStack
          pre := fun rb =>
            ⌜rb.x0 = namePtr ∧ rb.x1 = p ∧ rb.x2 = BitVec.ofNat 64 nameBs.length⌝ ∗
            ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
            ptsTo p dqStr (s ++ [0#8])
          post := fun _ rb' =>
            ⌜rb'.x0.truncate 32 = 0#32 ↔ (nameBs.length ≤ s.length ∧ s.take nameBs.length = nameBs)⌝ ∗
            ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
            ptsTo p dqStr (s ++ [0#8]) }) :
    AbiCallOk onExit (pl.symAddr "getenv") ctx
      (getenvParamSpec subStack namePtr (pl.symAddr "__environ") ndq edq dqArr dqStr
        nameBs namePad envp entries) := by
  obtain ⟨hsym, hven18, hven64⟩ := hpl
  unfold getenvParamCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getenvParamSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = namePtr ∧ 0#8 ∉ nameBs ∧
        namePtr.toNat + nameBs.length + 1 + namePad.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + subStack) ∗
        ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
        ptsToU64 (pl.symAddr "__environ") edq envp ∗
        (if envp = 0#64 then emp else muslEnvArrayPtsTo envp dqArr dqStr entries)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hname_nul, hname_bd⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call (hstrchrnul)
  have hcs0 := hcs
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = namePtr + BitVec.ofNat 64 (strchrnulParamIdx nameBs 0x3d#8)) (by sep_frame)
  intro hret0
  sym_steps
  have hstop_le : strchrnulParamIdx nameBs 0x3d#8 ≤ nameBs.length := strchrnulParamIdx_le nameBs 0x3d#8
  have hdiff : rb_ret.x0 - rb0.x0 = BitVec.ofNat 64 (strchrnulParamIdx nameBs 0x3d#8) := by
    rw [hret0, hx0]; bv_omega
  sym_branch heq0
  · -- `strchrnulParamIdx == 0`, so `nameBs = [] ∨ 0x3d#8 ∈ nameBs`
    have hstop0 : strchrnulParamIdx nameBs 0x3d#8 = 0 := by
      have heq_r : rb_ret.x0 = rb0.x0 := by simpa [subPState] using heq0
      have hz : BitVec.ofNat 64 (strchrnulParamIdx nameBs 0x3d#8) = 0#64 := by
        rw [← hdiff, heq_r]; bv_omega
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this; omega
    have hcond : envp = 0#64 ∨ nameBs = [] ∨ 0x3d#8 ∈ nameBs := by
      cases nameBs with
      | nil => exact Or.inr (Or.inl rfl)
      | cons b rest =>
        simp only [strchrnulParamIdx] at hstop0
        split at hstop0
        · rename_i hor
          rcases hor with rfl | rfl
          · exact absurd (List.mem_cons_self) hname_nul
          · exact Or.inr (Or.inr List.mem_cons_self)
        · omega
    rw [ite_eq_left hcond]
    sym_steps; sym_stack_free; sym_ret!
  · -- `strchrnulParamIdx > 0`: read `(nameBs ++ [0#8] ++ namePad)[strchrnulParamIdx]`
    have hstop_pos : 0 < strchrnulParamIdx nameBs 0x3d#8 := Classical.byContradiction fun h0 => by
      have hz : strchrnulParamIdx nameBs 0x3d#8 = 0 := by omega
      have hne_r : rb_ret.x0 ≠ rb0.x0 := by simpa [subPState] using heq0
      apply hne_r
      have : rb_ret.x0 - rb0.x0 = 0#64 := by rw [hdiff, hz]
      bv_omega
    rw [hret0]
    have hidx_lt : strchrnulParamIdx nameBs 0x3d#8 < (nameBs ++ [0#8] ++ namePad).length := by simp; omega
    have hfoc := ptsTo_focus_byte_eq namePtr ndq (nameBs ++ [0#8] ++ namePad)
      (strchrnulParamIdx nameBs 0x3d#8) hidx_lt
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hfoc) Entails.rfl) (by sep_perm))) ?_
    sym_steps
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsToU8 (namePtr + BitVec.ofNat 64 (strchrnulParamIdx nameBs 0x3d#8)) ndq
            (nameBs ++ [0#8] ++ namePad)[strchrnulParamIdx nameBs 0x3d#8] ∗
            PtsToFocusedRest namePtr ndq (nameBs ++ [0#8] ++ namePad) (strchrnulParamIdx nameBs 0x3d#8) 1) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hfoc.symm) Entails.rfl) (by sep_perm))) ?_
    sym_branch hnz_b
    · -- byte ≠ 0, so `nameBs` contains `'='` -> return NULL
      have hmem_eq : 0x3d#8 ∈ nameBs := by
        have hnot0 : (nameBs ++ [0#8] ++ namePad)[strchrnulParamIdx nameBs 0x3d#8] ≠ 0#8 := fun h0 =>
          absurd (by rw [h0]; rfl : BitVec.zeroExtend 64
              (nameBs ++ [0#8] ++ namePad)[strchrnulParamIdx nameBs 0x3d#8] = 0#64)
            (by simpa using hnz_b)
        have hlt_len : strchrnulParamIdx nameBs 0x3d#8 < nameBs.length := Classical.byContradiction fun hge => by
          have heq_len : strchrnulParamIdx nameBs 0x3d#8 = nameBs.length := by omega
          exact hnot0 (by simp [heq_len])
        exact (strchrnulParamIdx_lt_iff hname_nul).mp hlt_len
      rw [ite_eq_left (Or.inr (Or.inr hmem_eq))]
      sym_steps; sym_stack_free; sym_ret!
    · -- byte == 0: `nameBs ≠ []` and `0x3d#8 ∉ nameBs`, so `strchrnulParamIdx = nameBs.length`
      have hstop_eq : strchrnulParamIdx nameBs 0x3d#8 = nameBs.length := Classical.byContradiction fun hne => by
        have hlt_len : strchrnulParamIdx nameBs 0x3d#8 < nameBs.length := by omega
        have hb0 : (nameBs ++ [0#8] ++ namePad)[strchrnulParamIdx nameBs 0x3d#8] = 0#8 := by
          have h1 : BitVec.zeroExtend 64
              (nameBs ++ [0#8] ++ namePad)[strchrnulParamIdx nameBs 0x3d#8] = 0#64 := by simpa using hnz_b
          bv_solve
        have : nameBs[strchrnulParamIdx nameBs 0x3d#8] = 0#8 := by
          simpa [List.append_assoc, List.getElem_append_left hlt_len] using hb0
        exact hname_nul (this ▸ List.getElem_mem hlt_len)
      have hname_ne : nameBs ≠ [] := fun hnil => by subst hnil; simp [strchrnulParamIdx] at hstop_pos
      have hnot_eq : 0x3d#8 ∉ nameBs := by rw [← strchrnulParamIdx_lt_iff hname_nul]; omega
      sym_steps
      sym_branch henv_nz
      · -- `envp ≠ 0#64`: walk `entries` starting at `+0x54`
        have henvp_nz : envp ≠ 0#64 := by simpa using henv_nz
        rw [ite_eq_right henvp_nz, ite_eq_right (by rintro (h | h | h); exact henvp_nz h; exact hname_ne h; exact hnot_eq h)]
        unfold muslEnvArrayPtsTo
        refine Reaches.mono_pre
          (P' := ⌜envp.toNat + (entries.length + 1) * 8 ≤ 2 ^ 64⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun henv_bd => ?_)
        have hx21_val : rb_ret.x0 - rb0.x0 = BitVec.ofNat 64 nameBs.length := by rw [hdiff, hstop_eq]
        let stackSaved : SepProp :=
          StackBelow (rb0.sp - 48#64) subStack ∗
          ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) ∗
          ptsToUninit (rb0.sp - 48#64 + 32#64 + 8#64) 8
        have hep : ∀ (retVal : BitVec 64) (rb : MachineRegs) (R : SepProp),
            rb.x0 = retVal → rb.sp = rb0.sp - 48#64 →
            CalleeSavedPreserved rb0 { rb with
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } →
            Reaches onExit (pl.atomAddr getenvAtom.id + 0x40#64)
              (ctx ∗ regsOwn rb ∗ stackSaved ∗ R)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (48 + subStack) ∗ ⌜rb'.x0 = retVal⌝ ∗ R) := by
          intro retVal rb R hrx0 hrsp hrcs
          have hsp_al : rb.sp.toNat % 16 = 0 := by rw [hrsp]; bv_omega
          dsimp only [stackSaved]; rw [← hrsp]; sym_steps; rw [hrsp, hrx0]
          sym_stack_free; sym_ret!
        have hloop : ∀ (remEntries : List (BitVec 64 × List (BitVec 8)))
            (curEnvp : BitVec 64) (rb : MachineRegs) (R : SepProp),
            curEnvp.toNat + (remEntries.length + 1) * 8 ≤ 2 ^ 64 →
            rb.x19 = curEnvp → rb.x20 = namePtr → rb.x21 = BitVec.ofNat 64 nameBs.length →
            rb.sp = rb0.sp - 48#64 →
            CalleeSavedPreserved rb0 { rb with
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } →
            Reaches onExit (pl.atomAddr getenvAtom.id + 0x54#64)
              (ctx ∗ regsOwn rb ∗ stackSaved ∗
                ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
                ptsTo curEnvp dqArr (muslEnvPtrsBytes remEntries) ∗
                muslEnvStringsPtsTo dqStr remEntries ∗ R)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (48 + subStack) ∗
                ⌜rb'.x0 = muslEnvLookup nameBs remEntries⌝ ∗
                ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
                ptsTo curEnvp dqArr (muslEnvPtrsBytes remEntries) ∗
                muslEnvStringsPtsTo dqStr remEntries ∗ R) := by
          intro remEntries
          induction remEntries with
          | nil =>
            intro curEnvp rb R _ hx19 _ _ hrsp hrcs
            have hnil_bytes : muslEnvPtrsBytes [] = leBytes64 0#64 := rfl
            rw [hnil_bytes]
            change Reaches _ _ (ctx ∗ regsOwn rb ∗ stackSaved ∗
              ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
              ptsToU64 curEnvp dqArr 0#64 ∗ emp ∗ R) _
            rw [← hx19]; sym_steps 3; rw [hx19]
            sym_branch
            sym_steps 1
            refine Reaches.mono_pre ?_ (hep 0#64 { rb with x0 := 0#64, x1 := 0#64, x2 := rb.x21 }
              (ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
                ptsTo curEnvp dqArr (leBytes64 0#64) ∗ muslEnvStringsPtsTo dqStr [] ∗ R)
              rfl hrsp (by cases hrcs; constructor <;> assumption))
            dsimp only [stackSaved, muslEnvStringsPtsTo, ptsToU64]; rw [hx19]; sep_perm
          | cons hd tl ih =>
            intro curEnvp rb R hcur_bd hx19 hx20 hx21 hrsp hrcs
            rcases hd with ⟨p, s⟩
            have hptr_split : ptsTo curEnvp dqArr (muslEnvPtrsBytes ((p, s) :: tl)) =
                ptsToU64 curEnvp dqArr p ∗ ptsTo (curEnvp + 8#64) dqArr (muslEnvPtrsBytes tl) := by
              have hlen : (leBytes64 p).length + (muslEnvPtrsBytes tl).length ≤ 2 ^ 64 := by
                have htl_len : (muslEnvPtrsBytes tl).length = (tl.length + 1) * 8 := by
                  simp only [muslEnvPtrsBytes, List.length_append, List.length_flatMap]
                  have : ∀ l : List (BitVec 64 × List (BitVec 8)), (l.map (fun e => (leBytes64 e.1).length)).sum = l.length * 8 := by
                    intro l; induction l with
                    | nil => simp
                    | cons hd_l _ ihl =>
                      simp only [List.map_cons, List.sum_cons, List.length_cons, ihl]
                      have h8 : (leBytes64 hd_l.1).length = 8 := rfl
                      rw [h8]; omega
                  rw [this]; have h8 : (leBytes64 0#64).length = 8 := rfl; rw [h8]; omega
                have h8 : (leBytes64 p).length = 8 := rfl
                rw [h8, htl_len]; simp only [List.length_cons] at hcur_bd; omega
              simpa [muslEnvPtrsBytes, ptsToU64] using
                ptsTo_append (addr := curEnvp) (dq := dqArr) (bs1 := leBytes64 p) (bs2 := muslEnvPtrsBytes tl) hlen
            unfold muslEnvStringsPtsTo
            refine Reaches.mono_pre
              (P' := ⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
                (ctx ∗ regsOwn rb ∗ stackSaved ∗
                  ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
                  ptsToU64 curEnvp dqArr p ∗ ptsTo (curEnvp + 8#64) dqArr (muslEnvPtrsBytes tl) ∗
                  ptsTo p dqStr (s ++ [0#8]) ∗ muslEnvStringsPtsTo dqStr tl ∗ R))
              (by rw [hptr_split]; sep_perm)
              (Reaches.pure_left fun ⟨hp_nz, hs_nul, hp_bd⟩ => ?_)
            have hrsp_al : rb.sp.toNat % 16 = 0 := by rw [hrsp]; bv_omega
            rw [← hx19]; sym_steps 3; rw [hx19]
            sym_branch hnull_e
            · exfalso; exact hp_nz (by simpa using hnull_e)
            · rw [hx20, hx21]; dsimp only [stackSaved]; rw [← hrsp]
              sym_call (hstrncmp p s hs_nul hp_bd)
              rw [hrsp]
              have hcs_cmp := hcs
              refine Reaches.mono_pre
                (P' := ⌜rb_ret.x0.truncate 32 = 0#32 ↔ (nameBs.length ≤ s.length ∧ s.take nameBs.length = nameBs)⌝ ∗ _)
                (by sep_perm) (Reaches.pure_left fun hcmp_iff => ?_)
              have hrcs' : CalleeSavedPreserved rb0 { rb_ret with
                  x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } := by
                cases hrcs; cases hcs_cmp; constructor <;> (try assumption) <;>
                  first | rfl | exact Eq.trans ‹_› ‹_›
              have hcur_next_bd : (curEnvp + 8#64).toNat + (tl.length + 1) * 8 ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                simp only [List.length_cons] at hcur_bd
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              have hstep_next : ∀ (rb_n : MachineRegs),
                  ¬ (s.take nameBs.length = nameBs ∧ s[nameBs.length]? = some 0x3d#8) →
                  rb_n.x19 = curEnvp → rb_n.x20 = namePtr → rb_n.x21 = BitVec.ofNat 64 nameBs.length →
                  rb_n.sp = rb0.sp - 48#64 →
                  CalleeSavedPreserved rb0 { rb_n with
                    x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x29 := rb0.x29, sp := rb0.sp } →
                  Reaches onExit (pl.atomAddr getenvAtom.id + 0x50#64)
                    (ctx ∗ regsOwn rb_n ∗ stackSaved ∗
                      ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
                      ptsToU64 curEnvp dqArr p ∗ ptsTo (curEnvp + 8#64) dqArr (muslEnvPtrsBytes tl) ∗
                      ptsTo p dqStr (s ++ [0#8]) ∗ muslEnvStringsPtsTo dqStr tl ∗ R)
                    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                      regsOwn rb' ∗ StackBelow rb0.sp (48 + subStack) ∗
                      ⌜rb'.x0 = muslEnvLookup nameBs ((p, s) :: tl)⌝ ∗
                      ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
                      ptsTo curEnvp dqArr (muslEnvPtrsBytes ((p, s) :: tl)) ∗
                      (⌜p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗
                        ptsTo p dqStr (s ++ [0#8]) ∗ muslEnvStringsPtsTo dqStr tl) ∗ R) := by
                intro rb_n hno_m hx19_n hx20_n hx21_n hrsp_n hrcs_n
                have hlk : muslEnvLookup nameBs ((p, s) :: tl) = muslEnvLookup nameBs tl := by
                  simp [muslEnvLookup, muslEnvLookupVal, hno_m]
                rw [hlk]; sym_steps 1
                refine Reaches.mono_post (fun pc' => ?_)
                  (Reaches.mono_pre (by sep_perm)
                    (ih (curEnvp + 8#64) { rb_n with x19 := rb_n.x19 + 8#64 }
                      (ptsToU64 curEnvp dqArr p ∗ ptsTo p dqStr (s ++ [0#8]) ∗ R)
                      hcur_next_bd (by dsimp only; rw [hx19_n]) hx20_n hx21_n hrsp_n
                      (by cases hrcs_n; constructor <;> assumption)))
                · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
                  rw [hptr_split]
                  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
                    (Entails.trans
                      (sepConj_mono (pure_intro (P := emp)
                        (φ := p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64)
                        ⟨hp_nz, hs_nul, hp_bd⟩) Entails.rfl)
                      (by sep_perm))
              sym_branch hcmp_nz
              · have hno_match : ¬ (s.take nameBs.length = nameBs ∧ s[nameBs.length]? = some 0x3d#8) := by
                  rintro ⟨htake, heq⟩
                  have hle : nameBs.length ≤ s.length := by
                    cases hg : s[nameBs.length]? with
                    | none => rw [hg] at heq; cases heq
                    | some _ => exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1
                  exact absurd (hcmp_iff.mpr ⟨hle, htake⟩) (by simpa using hcmp_nz)
                refine Reaches.mono_pre (by dsimp only [stackSaved]; sep_perm)
                  (hstep_next { rb_ret with
                      x19 := curEnvp, x20 := namePtr, x21 := BitVec.ofNat 64 nameBs.length,
                      x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25,
                      x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := rb.x29,
                      sp := rb0.sp - 48#64 }
                    hno_match rfl rfl rfl rfl
                    (by cases hrcs; cases hcs_cmp; constructor <;> (try assumption) <;>
                      first | rfl | exact Eq.trans ‹_› ‹_›))
              · have hpref := hcmp_iff.mp (by simpa using hcmp_nz)
                have hidx_s : nameBs.length < (s ++ [0#8]).length := by simp; omega
                have hfoc_s := ptsTo_focus_byte_eq p dqStr (s ++ [0#8]) nameBs.length hidx_s
                refine Reaches.mono_pre
                  (Entails.trans (by sep_perm : _ ⊢ ptsTo p dqStr (s ++ [0#8]) ∗ _)
                    (Entails.trans (sepConj_mono (Entails.of_eq hfoc_s) Entails.rfl) (by sep_perm))) ?_
                have hx19_ret : rb_ret.x19 = curEnvp := hcs_cmp.x19_eq
                have hx21_ret : rb_ret.x21 = BitVec.ofNat 64 nameBs.length := hcs_cmp.x21_eq
                rw [← hx19_ret, ← hx21_ret]; sym_steps 3; rw [hx19_ret, hx21_ret]
                refine Reaches.mono_pre
                  (Entails.trans (by sep_perm : _ ⊢
                      (ptsToU8 (p + BitVec.ofNat 64 nameBs.length) dqStr (s ++ [0#8])[nameBs.length] ∗
                        PtsToFocusedRest p dqStr (s ++ [0#8]) nameBs.length 1) ∗ _)
                    (Entails.trans (sepConj_mono (Entails.of_eq hfoc_s.symm) Entails.rfl) (by sep_perm))) ?_
                sym_branch hne_eq
                · have hbyte_ne : (s ++ [0#8])[nameBs.length] ≠ 0x3d#8 := fun heq =>
                    absurd (by rw [heq]; decide :
                        BitVec.setWidth 32 (s ++ [0#8])[nameBs.length] = 61#32)
                      (by simpa [subPState] using hne_eq)
                  have hno_match : ¬ (s.take nameBs.length = nameBs ∧ s[nameBs.length]? = some 0x3d#8) := by
                    rintro ⟨_, hget⟩
                    have hlt_s : nameBs.length < s.length := (List.getElem?_eq_some_iff.mp hget).1
                    have hs_eq : s[nameBs.length] = 0x3d#8 := (List.getElem?_eq_some_iff.mp hget).2
                    exact hbyte_ne (by simpa [List.getElem_append_left hlt_s] using hs_eq)
                  refine Reaches.mono_pre
                    (by
                      dsimp only [stackSaved]
                      apply sepConj_mono Entails.rfl; apply sepConj_mono Entails.rfl
                      refine Entails.trans (by sep_perm : _ ⊢
                          ⌜BitVec.truncate 32 rb_ret.x0 = 0#32 ↔ nameBs.length ≤ s.length ∧ List.take nameBs.length s = nameBs⌝ ∗ _)
                        (pure_sepConj_elim_left fun _ => by sep_perm))
                    (hstep_next { rb_ret with
                        x0 := p, x1 := BitVec.zeroExtend 64 ((s ++ [0#8])[nameBs.length]'hidx_s),
                        x19 := curEnvp, x20 := namePtr, x21 := BitVec.ofNat 64 nameBs.length,
                        x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25,
                        x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := rb.x29,
                        sp := rb0.sp - 48#64,
                        pstate := subPState (BitVec.zeroExtend 32 ((s ++ [0#8])[nameBs.length]'hidx_s)) (BitVec.truncate 32 61#64) }
                      hno_match rfl rfl rfl rfl
                      (by cases hrcs; cases hcs_cmp; constructor <;> (try assumption) <;>
                        first | rfl | exact Eq.trans ‹_› ‹_›))
                · have hbyte_eq : (s ++ [0#8])[nameBs.length] = 0x3d#8 := by
                    have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (s ++ [0#8])[nameBs.length]) =
                        BitVec.truncate 32 61#64 := by simpa [subPState] using hne_eq
                    bv_solve
                  have hlt_s : nameBs.length < s.length := Classical.byContradiction fun hge => by
                    have heq_len : nameBs.length = s.length := by omega
                    have : (s ++ [0#8])[nameBs.length] = 0#8 := by simp [heq_len]
                    rw [this] at hbyte_eq; exact absurd hbyte_eq (by decide)
                  have hs_get : s[nameBs.length]? = some 0x3d#8 := by
                    rw [List.getElem?_eq_getElem hlt_s]
                    simpa [List.getElem_append_left hlt_s] using hbyte_eq
                  have hlk : muslEnvLookup nameBs ((p, s) :: tl) = p + BitVec.ofNat 64 (nameBs.length + 1) := by
                    simp [muslEnvLookup, muslEnvLookupVal, hpref.2, hs_get]
                  rw [hlk]; sym_steps 3
                  refine Reaches.mono_post (fun pc' => ?_)
                    (reaches_mono_pre_regs
                      (by
                        dsimp only [stackSaved]
                        refine Entails.trans (by sep_perm : _ ⊢
                            ⌜BitVec.truncate 32 rb_ret.x0 = 0#32 ↔ nameBs.length ≤ s.length ∧ List.take nameBs.length s = nameBs⌝ ∗ _)
                          (pure_sepConj_elim_left fun _ => by sep_perm))
                      (hep (p + BitVec.ofNat 64 (nameBs.length + 1)) _
                        (ptsTo namePtr ndq (nameBs ++ [0#8] ++ namePad) ∗
                          ptsToU64 curEnvp dqArr p ∗ ptsTo (curEnvp + 8#64) dqArr (muslEnvPtrsBytes tl) ∗
                          ptsTo p dqStr (s ++ [0#8]) ∗ muslEnvStringsPtsTo dqStr tl ∗ R)
                        (by dsimp only; congr 1; apply BitVec.eq_of_toNat_eq
                            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                        rfl
                        (by cases hrcs; cases hcs_cmp; constructor <;> (try assumption) <;>
                          first | rfl | exact Eq.trans ‹_› ‹_›)))
                  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
                    rw [hptr_split]
                    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
                      (Entails.trans
                        (sepConj_mono (pure_intro (P := emp)
                          (φ := p ≠ 0#64 ∧ 0#8 ∉ s ∧ p.toNat + s.length + 1 ≤ 2 ^ 64)
                          ⟨hp_nz, hs_nul, hp_bd⟩) Entails.rfl)
                        (by sep_perm))
        refine Reaches.mono_post (fun pc' => ?_)
          (reaches_mono_pre_regs
            (by
              dsimp only [stackSaved]
              have ha32 : rb0.sp - 48#64 + 16#64 + 16#64 = rb0.sp - 48#64 + 32#64 := by bv_omega
              rw [Nat.add_sub_cancel_left, ha32]
              refine Entails.trans (by sep_perm : _ ⊢
                  ⌜namePtr + BitVec.ofNat 64 (strchrnulParamIdx nameBs 61#8) =
                    namePtr + BitVec.ofNat 64 (strchrnulParamIdx nameBs 61#8)⌝ ∗
                  ⌜envp.toNat + (entries.length + 1) * 8 ≤ 2 ^ 64⌝ ∗ _)
                (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => by sep_perm))
            (hloop entries envp _ (ptsToU64 (pl.symAddr "__environ") edq envp)
              henv_bd rfl hx0 (by dsimp only; rw [← hret0]; exact hx21_val) rfl
              (by cases hcs0; constructor <;> (try rfl) <;> assumption)))
        · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (Entails.trans
              (sepConj_mono (pure_intro (P := emp)
                (φ := envp.toNat + (entries.length + 1) * 8 ≤ 2 ^ 64) henv_bd) Entails.rfl)
              (by sep_perm))
      · -- `envp == 0#64`: return `NULL`
        have henvp_z : envp = 0#64 := by simpa using henv_nz
        rw [ite_eq_left henvp_z, ite_eq_left (Or.inl henvp_z)]
        sym_steps; sym_stack_free; sym_ret!

end VerifiedLibraries.MuslRust
