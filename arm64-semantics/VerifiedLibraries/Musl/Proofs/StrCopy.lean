/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.ABI
public import ProofLib.Core.ObjUnit
public import ProofLib.Object.Types
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.Pure.StrCopy
public import VerifiedLibraries.Musl.Proofs.StrCopyAtoms
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.ShallowHelpers
import VerifiedLibraries.Musl.Generated.StrcpyV4
import VerifiedLibraries.Musl.Generated.StrncpyV4

public section
set_option autoImplicit false

namespace VerifiedLibraries.Musl

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.StrcpyV4
open VerifiedLibraries.Musl.Generated.StrncpyV4

/-! ## Shared Private Helpers -/

private theorem bv64_add_one {n : Nat} (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv64_sub {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 64)]
  · change (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat
    simp [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), hab]

private theorem zext32_ne_zero_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b != 0#32) = true ↔ b ≠ 0#8 := by
  constructor
  · intro h hb; subst hb; exact absurd h (by decide)
  · intro hNe
    simp only [bne_iff_ne, ne_eq]
    intro hZ
    apply hNe; apply BitVec.eq_of_toNat_eq
    have hNat := congrArg BitVec.toNat hZ
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hNat
    have := b.isLt; change b.toNat = 0; omega

private theorem zext32_eq_zero_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b == 0#32) = true ↔ b = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hZ : BitVec.zeroExtend 32 b = 0#32 := beq_iff_eq.mp h
    have hNat := congrArg BitVec.toNat hZ
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hNat
    have := b.isLt; change b.toNat = 0; omega
  · intro hb; subst hb; decide

private theorem spliceBytes_byte_step (pref oldDst : List (BitVec 8)) (j : Nat) (b : BitVec 8)
    (hp : pref.length = j) :
    spliceBytes (pref ++ oldDst.drop j) j 1 [b] = (pref ++ [b]) ++ oldDst.drop (j + 1) := by
  unfold spliceBytes
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show j + 1 - pref.length = 1 by omega, List.drop_drop, List.append_assoc]

private theorem loadVal_w8_byte (st : MemState) (oid i : Nat) (bs : Bytes)
    (hBytes : st.bytes oid = bs) (hi : i < bs.length) :
    st.loadVal .w8 ⟨oid, i, 1⟩ = .int .w8 bs[i] := by
  simp only [MemState.loadVal, MemState.readSlice, hBytes]
  rw [show (bs.drop i).take 1 = [bs[i]] by rw [List.drop_eq_getElem_cons hi]; rfl]
  rfl

private theorem resolves_origin0_w8 (st : MemState) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : Bytes) (j : Nat)
    (hOrig : st.origins = (MemState.ofMutImmut dst oldDst src dq srcBs).origins)
    (hNw : dst.toNat + oldDst.length ≤ 2 ^ 64) (hj : j < oldDst.length) :
    Resolves st.origins (dst + BitVec.ofNat 64 j) 1 ⟨0, j, 1⟩ := by
  rw [hOrig]; exact ⟨rfl, ⟨.mut, ⟨dst, oldDst.length⟩⟩, rfl, hNw, by show j + 1 ≤ oldDst.length; omega, rfl⟩

private theorem writable_origin0_w8 (st : MemState) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : Bytes) (j : Nat)
    (hOrig : st.origins = (MemState.ofMutImmut dst oldDst src dq srcBs).origins)
    (hNw : dst.toNat + oldDst.length ≤ 2 ^ 64) (hj : j < oldDst.length) :
    Writable st.origins ⟨0, j, 1⟩ := by
  rw [hOrig]; exact ⟨⟨.mut, ⟨dst, oldDst.length⟩⟩, rfl, rfl, hNw, by show j + 1 ≤ oldDst.length; omega⟩

private theorem resolves_origin1_w8 (st : MemState) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : Bytes) (i : Nat)
    (hOrig : st.origins = (MemState.ofMutImmut dst oldDst src dq srcBs).origins)
    (hNw : src.toNat + srcBs.length ≤ 2 ^ 64) (hi : i < srcBs.length) :
    Resolves st.origins (src + BitVec.ofNat 64 i) 1 ⟨1, i, 1⟩ := by
  rw [hOrig]; exact ⟨rfl, ⟨.immut dq, ⟨src, srcBs.length⟩⟩, rfl, hNw, by show i + 1 ≤ srcBs.length; omega, rfl⟩

private theorem interp_ofMutImmut_state (st : MemState) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst dstBs srcBs : Bytes)
    (hOrig : st.origins = (MemState.ofMutImmut dst oldDst src dq srcBs).origins)
    (h0 : st.bytes 0 = dstBs) (h1 : st.bytes 1 = srcBs) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st =
      ptsTo dst .full dstBs ∗ ptsTo src dq srcBs := by
  simp only [Shallow.interp, hOrig, MemState.ofMutImmut, Shallow.interpFrom,
    h0, h1, arm64Ipm_sepConj, arm64Ipm_ptsTo, arm64Ipm_emp, sepConj_emp]

private theorem wellSized_storeVal_origin0 (st : MemState) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : Bytes) (j : Nat) (v : Val)
    (hOrig : st.origins = (MemState.ofMutImmut dst oldDst src dq srcBs).origins)
    (hWs : st.WellSized) (hj : j < oldDst.length) :
    (st.storeVal .w8 ⟨0, j, 1⟩ v).WellSized := by
  refine wellSized_storeVal hWs rfl ?_
  intro o ho; rw [hOrig] at ho
  simp only [MemState.ofMutImmut, List.getElem?_cons_zero, Option.some.injEq] at ho
  subst ho; change j + 1 ≤ oldDst.length; omega

private theorem matchesNoRelocAtom_strcpyAtomOf (id : AtomId) :
    matchesNoRelocAtom strcpyCanonAtom (strcpyAtomOf id) = true := by
  simp [matchesNoRelocAtom, strcpyCanonAtom, strcpyAtomOf]

private theorem matchesNoRelocAtom_strncpyAtomOf (id : AtomId) :
    matchesNoRelocAtom strncpyCanonAtom (strncpyAtomOf id) = true := by
  simp [matchesNoRelocAtom, strncpyCanonAtom, strncpyAtomOf]

private theorem entails_emp_any (P : SepProp) : P ⊢ emp :=
  Entails.trans (Entails.of_eq (sepConj_emp P).symm) (sepConj_elim_right P emp)

private theorem ptsTo_va_lt_2_64 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  refine Entails.trans (extract_pers (ptsTo_va_bound hne)) ?_
  refine sepConj_mono_left _ (pure_elim fun h => pure_intro ?_)
  change addr.toNat + bs.length ≤ 2 ^ 48 at h; omega

private theorem ptsToUninit_va_lt_2_64 {addr : BitVec 64} {len : Nat} (hpos : 0 < len) :
    ptsToUninit addr len ⊢ ⌜addr.toNat + len < 2 ^ 64⌝ ∗ ptsToUninit addr len := by
  refine Entails.trans (extract_pers (ptsToUninit_va_bound hpos)) ?_
  refine sepConj_mono_left _ (pure_elim fun h => pure_intro ?_)
  change addr.toNat + len ≤ 2 ^ 48 at h; omega

private theorem ptsTo_n_lt_2_64 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hle : n ≤ bs.length) :
    ptsTo addr dq bs ⊢ ⌜n < 2 ^ 64 ∧ addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine Entails.trans ptsTo_noWrap (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, h⟩))
  · have hne : bs ≠ [] := fun h => by subst h; simp at hle; omega
    exact Entails.trans (ptsTo_va_lt_2_64 hne)
      (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, by omega⟩))

private theorem ptsToUninit_n_lt_2_64 {addr : BitVec 64} {len n : Nat} (hle : n ≤ len) :
    ptsToUninit addr len ⊢ ⌜n < 2 ^ 64 ∧ addr.toNat + len ≤ 2 ^ 64⌝ ∗ ptsToUninit addr len := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine Entails.trans (shallow_ptsToUninit_noWrap addr len)
      (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, h⟩))
  · exact Entails.trans (ptsToUninit_va_lt_2_64 (by omega))
      (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, by omega⟩))

private theorem strncpySrcOk_lt {srcBs : List (BitVec 8)} {n i : Nat}
    (hok : strncpySrcOk srcBs n) (hi : i < n)
    (hnz : ∀ j, j < i → ∃ hj', srcBs[j]'hj' ≠ 0#8) :
    i < srcBs.length := by
  rcases hok with hle | ⟨k, hk, _, hzk⟩
  · omega
  · cases Nat.lt_or_ge k i with
    | inl hki =>
      rcases hnz k hki with ⟨_, hne⟩
      exact absurd hzk hne
    | inr hik => omega

/-! ## `strcpy` Specifications -/

@[expose] def strcpyPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
      s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full ((s ++ [0#8]) ++ oldDst.drop (s.length + 1)) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

@[expose] def strcpySpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ oldDst.length = s.length + 1⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strcpyUninitSpec (dst src : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s⌝ ∗
      ptsToUninit dst (s.length + 1) ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strcpyUninitPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ dstLen⌝ ∗
      ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (s ++ [0#8]) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1)) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

/-! ## `strncpy` Specifications -/

@[expose] def strncpyBufPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
      n ≤ oldDst.length ∧ strncpySrcOk srcBs n ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq srcBs
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBufBytes srcBs n ++ oldDst.drop n) ∗
      ptsTo src dq srcBs

@[expose] def strncpyBufSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧
      oldDst.length = n ∧ n ≤ srcBs.length⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq srcBs
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBufBytes srcBs n) ∗ ptsTo src dq srcBs

@[expose] def strncpyPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n ++ oldDst.drop n) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

@[expose] def strncpySpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ oldDst.length = n⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strncpyUninitSpec (dst src : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s⌝ ∗
      ptsToUninit dst n ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strncpyUninitPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ dstLen⌝ ∗
      ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n) ∗
      ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

#derive_abi_frames strcpyPaddedSpec strcpySpec strcpyUninitSpec strcpyUninitPaddedSpec
#derive_abi_frames strncpyBufPaddedSpec strncpyBufSpec strncpyPaddedSpec strncpySpec strncpyUninitSpec strncpyUninitPaddedSpec

/-! ## `strcpy` Proofs -/

private theorem strcpy_padded_v4_fnSpecAt
    (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8))
    (hNoNul : 0#8 ∉ s) (hDstLen : s.length + 1 ≤ oldDst.length)
    (hLen64 : s.length + 1 < 2 ^ 64)
    (hDstNw : dst.toNat + oldDst.length ≤ 2 ^ 64)
    (hSrcNw : src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64)
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true) :
    let srcBs := s ++ 0#8 :: srcTail
    let st0 := MemState.ofMutImmut dst oldDst src dq srcBs
    let v4Spec := mkV4GprMemSpec 0 2 1 st0
      (fun xs => xs = [dst, src])
      (fun _ rs st' =>
        rs = [dst] ∧ st'.origins = st0.origins ∧
        st'.bytes 0 = (s ++ [0#8]) ++ oldDst.drop (s.length + 1) ∧ st'.bytes 1 = srcBs)
    CodeAtomLoaded atom pl ⊢
      FnSpecAt onExit (pl.atomAddr atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 2 1 16 .sysv) v4Spec) := by
  intro srcBs st0 v4Spec
  have hSrcBsLen : srcBs.length = s.length + 1 + srcTail.length := by
    simp only [srcBs, List.length_append, List.length_cons]; omega
  have hSrcNw' : src.toNat + srcBs.length ≤ 2 ^ 64 := by omega
  have hSrcTake : srcBs.take (s.length + 1) = s ++ [0#8] := by
    simp only [srcBs]
    rw [List.take_append, List.take_of_length_le (by omega),
      show s.length + 1 - s.length = 1 by omega]; rfl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  let pl' := constAtomAddrPlacement atom.id pl
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) envCtx strcpy_cc 16 .sysv strcpy_l2 :=
    strcpy_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (entails_emp_any _) (atomVeneersLoaded_of_noRelocs rfl))
  let pre0 : List Val → MemState → Prop := fun args st =>
    args = [.int .w64 dst, .int .w64 src] ∧ st = st0
  let T : List Val → (AllocaId → BitVec 64) → MemState →
      BlockId → List Val → MemState → Prop := fun _ _ _ b args st =>
    st.origins = st0.origins ∧ st.WellSized ∧ st.bytes 1 = srcBs ∧
    match b with
    | 0 => args = [.int .w64 dst, .int .w64 src] ∧ st.bytes 0 = oldDst
    | 1 => ∃ i : Nat, i ≤ s.length ∧
        args = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 i)] ∧
        st.bytes 0 = oldDst
    | 2 | 3 => args = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 (s.length + 1))] ∧
        st.bytes 0 = oldDst
    | 4 => ∃ j : Nat, j < s.length + 1 ∧
        args = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 (s.length + 1)),
          .int .w64 (BitVec.ofNat 64 j)] ∧
        st.bytes 0 = srcBs.take j ++ oldDst.drop j
    | 5 => args = [.int .w64 dst] ∧ st.bytes 0 = (s ++ [0#8]) ++ oldDst.drop (s.length + 1)
    | _ => False
  let μ : List Val → (AllocaId → BitVec 64) → MemState →
      BlockId → List Val → MemState → Nat := fun _ _ _ b args _ =>
    match b, args with
    | 0, _ => 2 * s.length + 10
    | 1, [_, _, .int .w64 i] => (s.length - i.toNat) + (s.length + 1) + 5
    | 2, _ => (s.length + 1) + 4
    | 3, _ => (s.length + 1) + 3
    | 4, [_, _, _, .int .w64 j] => (s.length + 1 - j.toNat) + 2
    | _, _ => 0
  have hPack : ∀ args, v4Spec.pre args ⊢ ∃ₛ st : MemState, ⌜pre0 args st⌝ ∗ Shallow.interp st := by
    intro args; dsimp only [v4Spec, mkV4GprMemSpec]
    refine matchGprList_elim2
      (Q := fun vs => ∃ₛ st : MemState, ⌜pre0 vs st⌝ ∗ Shallow.interp st) fun p0 p1 => ?_
    refine pure_sepConj_elim_left fun hEq => ?_
    injection hEq with h0 h1; injection h1 with h1 _; subst p0 p1
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_
      (sepExists_intro (fun st => ⌜pre0 [.int .w64 dst, .int .w64 src] st⌝ ∗ Shallow.interp st) st0)
    exact sepConj_mono_left _ (pure_intro ⟨rfl, rfl⟩)
  refine fnSpecAt_of_cfgTable_mem_abiNoTpidr_noAllocas
    (pre := pre0) [0, 1, 2, 3, 4, 5] T μ (callConvToCallSig?_tplCc2_1 16) hLower hPack
    (by decide) (fun _ _ _ ⟨hA, hSt⟩ => by
      subst hSt; exact ⟨rfl, MemState.wellSized_ofMutImmut dst oldDst src dq srcBs, rfl, hA, rfl⟩) ?_
  intro args0 ab stInit ⟨hArgs0, hStInit⟩
  v4_cfg_cases
  · rcases hInv with ⟨hOrig, hWs, h1, rfl, h0⟩
    v4_vcgen
    · exact ⟨hOrig, hWs, h1, 0, Nat.zero_le _, rfl, h0⟩
    · simp only [μ] at hMeas ⊢; omega
  · rcases hInv with ⟨hOrig, hWs, h1, i, hiLe, rfl, h0⟩
    have hiLt : i < srcBs.length := by omega
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_erased (w := .w8) (s := ⟨1, i, 1⟩) rfl
      (resolves_origin1_w8 w dst src dq oldDst srcBs i hOrig hSrcNw' hiLt) hWs ?_
    rw [loadVal_w8_byte w 1 i srcBs h1 hiLt]
    wp_erased_pure; wp_erased_split hCond
    · have hbNe : srcBs[i]'hiLt ≠ 0#8 := (zext32_ne_zero_iff _).mp hCond
      have hiLtS : i < s.length := by
        cases Nat.lt_or_eq_of_le hiLe with
        | inl h => exact h
        | inr hiEq => subst hiEq; exact absurd (by simp [srcBs]) hbNe
      have hAdd := bv64_add_one (by omega : i + 1 < 2 ^ 64)
      refine hJump 1 (by decide) _ w ⟨hOrig, hWs, h1, i + 1, by omega, by rw [hAdd], h0⟩ ?_
      rw [hAdd]; simp only [μ, BitVec.toNat_ofNat, W.bits,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at hMeas ⊢
      omega
    · have hbEq : srcBs[i]'hiLt = 0#8 := Classical.byContradiction fun hNe => by
        rw [(zext32_ne_zero_iff _).mpr hNe] at hCond; cases hCond
      have hiEq : i = s.length := by
        cases Nat.lt_or_eq_of_le hiLe with
        | inr h => exact h
        | inl hiLtS =>
          have hMem : srcBs[i]'hiLt = s[i]'hiLtS := by simp [srcBs, List.getElem_append_left hiLtS]
          rw [hMem] at hbEq; exact absurd (hbEq ▸ List.getElem_mem hiLtS) hNoNul
      subst hiEq
      have hAdd := bv64_add_one hLen64
      refine hJump 2 (by decide) _ w ⟨hOrig, hWs, h1, by rw [hAdd], h0⟩ ?_
      simp only [μ] at hMeas ⊢; omega
  · rcases hInv with ⟨hOrig, hWs, h1, rfl, h0⟩
    wp_erased_steps; wp_erased_split hCond
    · exfalso
      have hZ : (BitVec.ofNat 64 (s.length + 1)).toNat = 0 := by
        have hEq := of_decide_eq_true (by simpa using hCond)
        simpa using congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen64] at hZ; omega
    · refine hJump 3 (by decide) _ w ⟨hOrig, hWs, h1, rfl, h0⟩ ?_
      simp only [μ] at hMeas ⊢; omega
  · rcases hInv with ⟨hOrig, hWs, h1, rfl, h0⟩
    v4_vcgen
    · exact ⟨hOrig, hWs, h1, 0, by omega, rfl, by simpa using h0⟩
    · simp only [μ] at hMeas ⊢; omega
  · rcases hInv with ⟨hOrig, hWs, h1, j, hjLt, rfl, h0⟩
    have hjSrc : j < srcBs.length := by omega
    have hjDst : j < oldDst.length := by omega
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_erased (w := .w8) (s := ⟨1, j, 1⟩) rfl
      (resolves_origin1_w8 w dst src dq oldDst srcBs j hOrig hSrcNw' hjSrc) hWs ?_
    rw [loadVal_w8_byte w 1 j srcBs h1 hjSrc]; wp_erased_pure
    refine wpOps_cons_store_shallow_erased (w := .w8) (s := ⟨0, j, 1⟩) rfl
      (writable_origin0_w8 w dst src dq oldDst srcBs j hOrig hDstNw hjDst)
      (resolves_origin0_w8 w dst src dq oldDst srcBs j hOrig hDstNw hjDst) hWs ?_
    wp_erased_pure
    let w' := w.storeVal .w8 ⟨0, j, 1⟩ (.int .w8 (srcBs[j]'hjSrc))
    have hOrig' : w'.origins = st0.origins := by simp [w', origins_storeVal, hOrig, st0]
    have hWs' : w'.WellSized :=
      wellSized_storeVal_origin0 w dst src dq oldDst srcBs j _ hOrig hWs hjDst
    have h1' : w'.bytes 1 = srcBs := by
      simp [w', MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, h1]
    have h0' : w'.bytes 0 = srcBs.take (j + 1) ++ oldDst.drop (j + 1) := by
      change spliceBytes (w.bytes 0) j 1 [srcBs[j]'hjSrc] = _
      rw [h0, spliceBytes_byte_step (srcBs.take j) oldDst j (srcBs[j]'hjSrc)
        (by rw [List.length_take]; omega),
        List.take_add_one, List.getElem?_eq_getElem hjSrc, Option.toList_some]
    have hAdd := bv64_add_one (by omega : j + 1 < 2 ^ 64)
    wp_erased_split hCond
    · have hUlt : j + 1 < s.length + 1 := by
        rw [hAdd] at hCond
        have hLtBv : (j + 1) % 2 ^ 64 < (s.length + 1) % 2 ^ 64 := by
          simpa [BitVec.ult, W.bits] using hCond
        rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hLen64] at hLtBv
        exact hLtBv
      refine hJump 4 (by decide) _ w' ⟨hOrig', hWs', h1', j + 1, hUlt, by rw [hAdd], h0'⟩ ?_
      rw [hAdd]; simp only [μ, BitVec.toNat_ofNat, W.bits,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)] at hMeas ⊢
      omega
    · have hjEq : j + 1 = s.length + 1 := by
        rw [hAdd] at hCond
        have hGeBv : (s.length + 1) % 2 ^ 64 ≤ (j + 1) % 2 ^ 64 := by
          simpa [BitVec.ult, W.bits] using hCond
        rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hLen64] at hGeBv
        omega
      rw [hjEq, hSrcTake] at h0'
      refine hJump 5 (by decide) _ w' ⟨hOrig', hWs', h1', rfl, h0'⟩ ?_
      simp only [μ] at hMeas ⊢; omega
  · rcases hInv with ⟨hOrig, hWs, h1, rfl, h0⟩
    v4_vcgen
    subst hArgs0 hStInit
    dsimp only [v4Spec, mkV4GprMemSpec, mkV4GprSpec, matchGprList]
    refine Entails.trans (sepConj_elim_left _ F) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_ (sepExists_intro _ w)
    exact sepConj_mono_left _ (pure_intro ⟨rfl, hOrig, h0, h1⟩)

theorem strcpy_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpyPaddedSpec dst src dq oldDst s srcTail) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
        s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
        src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by dsimp only [strcpyPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hNoNul, hDstLen, hLen64, hDstNw, hSrcNw⟩ => ?_
  have hAbi := abiCallOk_of_fnSpecAt (strcpy_padded_v4_fnSpecAt onExit atom pl dst src dq
    oldDst s srcTail hNoNul hDstLen hLen64 hDstNw hSrcNw hMatch)
  refine Reaches.conseq ?_ (fun pc' => ?_) (hAbi rb 16 hsp (Nat.le_refl 16))
  · have hReadArgs : (CallSig.c 2 1 16 .sysv).readArgs rb = [.gpr rb.x0, .gpr rb.x1] := rfl
    dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, mkV4GprMemSpec, mkV4GprSpec]
    rw [hReadArgs]
    simp only [List.map, abiValToValExact, matchGprList, hx0, hx1, interp_ofMutImmut]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro trivial)) ?_; sep_perm
  · dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, mkV4GprMemSpec, mkV4GprSpec,
      strcpyPaddedSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hReadRets : (CallSig.c 2 1 16 .sysv).readRets rb' = [.gpr rb'.x0] := rfl
    rw [hReadRets]; simp only [List.map, abiValToValExact, matchGprList]
    refine sepExists_elim fun st' => pure_sepConj_elim_left fun ⟨hRet, hOrig', h0', h1'⟩ => ?_
    have hRx0 : rb'.x0 = dst := by injection hRet
    rw [interp_ofMutImmut_state st' dst src dq oldDst _ _ hOrig' h0' h1']
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]; exact sepConj_mono_left _ (pure_intro hRx0)

theorem strcpy_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpyPaddedSpec dst src dq oldDst s srcTail) :=
  strcpy_padded_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq oldDst s srcTail
    (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyPaddedSpec dst src dq oldDst s srcTail) := by
  rw [hsym]; exact (strcpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail hMatch).mono_ctx hcode

theorem strcpy_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyPaddedSpec dst src dq oldDst s srcTail) :=
  strcpy_padded_codeAtom_sym_ok hsym hcode dst src dq oldDst s srcTail (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpySpec dst src dq oldDst s) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ oldDst.length = s.length + 1⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])))
    (by dsimp only [strcpySpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hNoNul, hLen⟩ => ?_
  have hDrop : oldDst.drop (s.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strcpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s [] hMatch rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strcpyPaddedSpec]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono ptsTo_noWrap (ptsTo_va_lt_2_64 (by simp)))))) ?_
    refine Entails.trans (Q := ⌜dst.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
        ⌜src.toNat + (s ++ [0#8]).length < 2 ^ 64⌝ ∗
        (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8]))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hDstNw => pure_sepConj_elim_left fun hSrcLt => ?_
    simp only [List.length_append, List.length_singleton] at hSrcLt
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
      s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + s.length + 1 + ([] : List (BitVec 8)).length ≤ 2 ^ 64)
      ⟨hx0, hx1, hNoNul, by omega, by omega, hDstNw, by simp; omega⟩)) ?_; sep_perm
  · dsimp only [strcpyPaddedSpec, strcpySpec]; rw [hDrop, List.append_nil]; exact Entails.refl _

theorem strcpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpySpec dst src dq oldDst s) :=
  strcpy_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq oldDst s (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpySpec dst src dq oldDst s) := by
  rw [hsym]; exact (strcpy_codeAtom_ok onExit atom pl dst src dq oldDst s hMatch).mono_ctx hcode

theorem strcpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpySpec dst src dq oldDst s) :=
  strcpy_codeAtom_sym_ok hsym hcode dst src dq oldDst s (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ dstLen⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by dsimp only [strcpyUninitPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hNoNul, hDstLen⟩ => ?_
  refine Reaches.conseq (P' := ⌜dst.toNat + dstLen < 2 ^ 64⌝ ∗
      ⌜src.toNat + (s ++ 0#8 :: srcTail).length < 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (ptsToUninit_va_lt_2_64 (by omega)) (ptsTo_va_lt_2_64 (by simp)))))) (by sep_perm))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun hDstLt => Reaches.pure_left fun hSrcLt => ?_
  simp only [List.length_append, List.length_cons] at hSrcLt
  have hSplit : ptsToUninit dst dstLen = (ptsToUninit dst (s.length + 1) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1))) := by
    rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hDstLen]
  refine Reaches.conseq (P' := ptsToUninit dst (s.length + 1) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1)) ∗
        CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by rw [hSplit]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.materialize_uninit dst (s.length + 1) fun oldDst hOldLen => ?_
  have hDrop : oldDst.drop (s.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
  have hPad := (strcpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail hMatch).frame
    (ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1)))
  refine Reaches.conseq ?_ (fun pc' => ?_) (hPad rb 16 hsp (Nat.le_refl 16))
  · dsimp only [AbiSpec.frame, strcpyPaddedSpec]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
      s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64)
      ⟨hx0, hx1, hNoNul, by omega, by omega, by omega, by omega⟩)) ?_; sep_perm
  · dsimp only [AbiSpec.frame, strcpyPaddedSpec, strcpyUninitPaddedSpec]
    rw [hDrop, List.append_nil]; refine sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)

theorem strcpy_uninit_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) :=
  strcpy_uninit_padded_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq dstLen s srcTail
    (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) := by
  rw [hsym]; exact (strcpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq dstLen s srcTail hMatch).mono_ctx hcode

theorem strcpy_uninit_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) :=
  strcpy_uninit_padded_codeAtom_sym_ok hsym hcode dst src dq dstLen s srcTail (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpyUninitSpec dst src dq s) := by
  refine AbiCallOk.conseq (spec := strcpyUninitPaddedSpec dst src dq (s.length + 1) s [])
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (strcpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq (s.length + 1) s [] hMatch)
  · dsimp only [strcpyUninitSpec, strcpyUninitPaddedSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hNoNul⟩ => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]; exact sepConj_mono (pure_intro ⟨hx0, hx1, hNoNul, Nat.le_refl _⟩) (Entails.refl _)
  · dsimp only [strcpyUninitPaddedSpec, strcpyUninitSpec]; rw [Nat.sub_self, ptsToUninit_zero]; sep_perm

theorem strcpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpyUninitSpec dst src dq s) :=
  strcpy_uninit_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq s (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitSpec dst src dq s) := by
  rw [hsym]; exact (strcpy_uninit_codeAtom_ok onExit atom pl dst src dq s hMatch).mono_ctx hcode

theorem strcpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitSpec dst src dq s) :=
  strcpy_uninit_codeAtom_sym_ok hsym hcode dst src dq s (matchesNoRelocAtom_strcpyAtomOf id)

/-! ## `strncpy` Proofs -/

private def strncpyNoNulPrefix (srcBs : List (BitVec 8)) (i : Nat) : Prop :=
  ∀ t, t < i → ∃ ht', srcBs[t]'ht' ≠ 0#8

private def strncpyFirstNulAt (srcBs : List (BitVec 8)) (n k : Nat) : Prop :=
  ∃ hk : k < srcBs.length, k < n ∧
    (∀ t (ht : t < k), srcBs[t]'(Nat.lt_trans ht hk) ≠ 0#8) ∧ srcBs[k]'hk = 0#8

private def strncpyT (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (b : BlockId) (args : List Val) (st : MemState) : Prop :=
  let st0 := MemState.ofMutImmut dst oldDst src dq srcBs
  let nBv := BitVec.ofNat 64 n
  st.origins = st0.origins ∧ st.WellSized ∧ st.bytes 1 = srcBs ∧
  match b with
  | 0 => args = [.int .w64 dst, .int .w64 src, .int .w64 nBv] ∧ st.bytes 0 = oldDst
  | 1 => 0 < n ∧ args = [.int .w64 dst, .int .w64 src, .int .w64 nBv] ∧ st.bytes 0 = oldDst
  | 2 => ∃ i : Nat, i < n ∧ strncpyNoNulPrefix srcBs i ∧
      args = [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 i)] ∧
      st.bytes 0 = oldDst
  | 3 => ∃ i : Nat, i < n ∧ strncpyNoNulPrefix srcBs (i + 1) ∧ i < srcBs.length ∧
      args = [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 i)] ∧
      st.bytes 0 = oldDst
  | 4 => 0 < n ∧ n ≤ srcBs.length ∧ strncpyNoNulPrefix srcBs n ∧
      args = [.int .w64 dst, .int .w64 src, .int .w64 nBv] ∧ st.bytes 0 = oldDst
  | 5 => ∃ j : Nat, j < n ∧ n ≤ srcBs.length ∧ strncpyNoNulPrefix srcBs n ∧
      args = [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 j)] ∧
      st.bytes 0 = srcBs.take j ++ oldDst.drop j
  | 6 | 13 => args = [.int .w64 dst] ∧
      st.bytes 0 = cStrncpyBufBytes srcBs n ++ oldDst.drop n
  | 7 => ∃ k : Nat, strncpyFirstNulAt srcBs n k ∧
      args = [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 k)] ∧
      st.bytes 0 = oldDst
  | 8 => ∃ k : Nat, 0 < k ∧ strncpyFirstNulAt srcBs n k ∧
      args = [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 k),
        .int .w64 (BitVec.ofNat 64 k)] ∧
      st.bytes 0 = oldDst
  | 9 => ∃ k j : Nat, j < k ∧ strncpyFirstNulAt srcBs n k ∧
      args = [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 k),
        .int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 j)] ∧
      st.bytes 0 = srcBs.take j ++ oldDst.drop j
  | 10 => ∃ k : Nat, strncpyFirstNulAt srcBs n k ∧
      args = [.int .w64 dst, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 k),
        .int .w64 (BitVec.ofNat 64 k)] ∧
      st.bytes 0 = srcBs.take k ++ oldDst.drop k
  | 11 => ∃ k : Nat, strncpyFirstNulAt srcBs n k ∧
      args = [.int .w64 dst, .int .w64 (BitVec.ofNat 64 k),
        .int .w64 (BitVec.ofNat 64 (n - k)), .bool true] ∧
      st.bytes 0 = srcBs.take k ++ oldDst.drop k
  | 12 => ∃ k p : Nat, k ≤ p ∧ p < n ∧ strncpyFirstNulAt srcBs n k ∧
      args = [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 p),
        .int .w64 (BitVec.ofNat 64 (n - p))] ∧
      st.bytes 0 = (srcBs.take k ++ List.replicate (p - k) 0#8) ++ oldDst.drop p
  | _ => False

private def strncpyMu (n : Nat) (b : BlockId) (args : List Val) : Nat :=
  match b, args with
  | 0, _ => 4 * n + 20
  | 1, _ => 4 * n + 19
  | 2, [_, _, _, .int .w64 i] => 2 * (n - i.toNat) + 2 * n + 16
  | 3, [_, _, _, .int .w64 i] => 2 * (n - i.toNat) + 2 * n + 15
  | 4, _ => 2 * n + 10
  | 5, [_, _, _, .int .w64 j] => (n - j.toNat) + 5
  | 7, _ => 2 * n + 10
  | 8, _ => 2 * n + 9
  | 9, [_, _, _, _, .int .w64 cl, .int .w64 j] => (cl.toNat - j.toNat) + n + 6
  | 10, _ => n + 4
  | 11, _ => n + 3
  | 12, [_, _, .int .w64 rem] => rem.toNat + 1
  | _, _ => 0

private def strncpyBlocks : List BlockId := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

private theorem strncpy_step_blocks_0_to_5
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {dst src : BitVec 64} {dq : Dfrac} {oldDst srcBs : List (BitVec 8)} {n : Nat}
    (hn64 : n < 2 ^ 64) (hDstLen : n ≤ oldDst.length) (hSrcOk : strncpySrcOk srcBs n)
    (hDstNw : dst.toNat + oldDst.length ≤ 2 ^ 64) (hSrcNw : src.toNat + srcBs.length ≤ 2 ^ 64)
    {b : BlockId} (hb : b ∈ [0, 1, 2, 3, 4, 5])
    {args : List Val} {w : MemState} {F : SepProp} {m : Nat}
    (hInv : strncpyT dst src dq oldDst srcBs n b args w)
    (hMeas : strncpyMu n b args = m)
    (hJump : ∀ b' ∈ strncpyBlocks, ∀ args' st',
      strncpyT dst src dq oldDst srcBs n b' args' st' → strncpyMu n b' args' < m →
      (Shallow.interp st' ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strncpy_l2 ab post post
          (fun out _ => onExit out) b' args') :
    (Shallow.interp w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strncpy_l2 ab post post
        (fun out _ => onExit out) b args := by
  let st0 := MemState.ofMutImmut dst oldDst src dq srcBs
  let nBv := BitVec.ofNat 64 n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · -- Block 0: check n == 0
    rcases hInv with ⟨hOrig, hWs, h1, rfl, h0⟩
    wp_erased_steps; wp_erased_split hCond
    · have hn0 : n = 0 := by
        have hEq := of_decide_eq_true (by simpa using hCond)
        have hNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at hNat; omega
      subst hn0
      refine hJump 6 (by decide) _ w ⟨hOrig, hWs, h1, rfl, by simp [cStrncpyBufBytes_zero, h0]⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
    · have hnPos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · exfalso; simp at hCond
        · exact h
      refine hJump 1 (by decide) _ w ⟨hOrig, hWs, h1, hnPos, rfl, h0⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 1: init i = 0, br 2
    rcases hInv with ⟨hOrig, hWs, h1, hnPos, rfl, h0⟩
    v4_vcgen
    · exact ⟨hOrig, hWs, h1, 0, hnPos, fun _ ht => by omega, rfl, h0⟩
    · simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 2: scan loop — load src[i], check == 0
    rcases hInv with ⟨hOrig, hWs, h1, i, hiN, hNz, rfl, h0⟩
    have hiSrc : i < srcBs.length := strncpySrcOk_lt hSrcOk hiN hNz
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_erased (w := .w8) (s := ⟨1, i, 1⟩) rfl
      (resolves_origin1_w8 w dst src dq oldDst srcBs i hOrig hSrcNw hiSrc) hWs ?_
    rw [loadVal_w8_byte w 1 i srcBs h1 hiSrc]
    wp_erased_pure; wp_erased_split hCond
    · have hb0 : srcBs[i]'hiSrc = 0#8 := (zext32_eq_zero_iff _).mp hCond
      have hFirst : strncpyFirstNulAt srcBs n i :=
        ⟨hiSrc, hiN, fun t ht => by rcases hNz t ht with ⟨_, hne⟩; exact hne, hb0⟩
      refine hJump 7 (by decide) _ w ⟨hOrig, hWs, h1, i, hFirst, rfl, h0⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
    · have hbNe : srcBs[i]'hiSrc ≠ 0#8 := fun hb => by
        rw [(zext32_eq_zero_iff _).mpr hb] at hCond; cases hCond
      have hNz' : strncpyNoNulPrefix srcBs (i + 1) := fun t ht => by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
        | inl hlt => exact hNz t hlt
        | inr heq => subst heq; exact ⟨hiSrc, hbNe⟩
      refine hJump 3 (by decide) _ w ⟨hOrig, hWs, h1, i, hiN, hNz', hiSrc, rfl, h0⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 3: i' = i + 1, check n ≠ i'
    rcases hInv with ⟨hOrig, hWs, h1, i, hiN, hNz', hiSrc, rfl, h0⟩
    have hAdd := bv64_add_one (by omega : i + 1 < 2 ^ 64)
    wp_erased_steps; wp_erased_split hCond
    · have hi'N : i + 1 < n := by
        rw [hAdd] at hCond
        have hNe : nBv ≠ BitVec.ofNat 64 (i + 1) := by simpa [bne_iff_ne] using hCond
        cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hiN) with
        | inl h => exact h
        | inr heq => exact absurd (congrArg (BitVec.ofNat 64) heq.symm) hNe
      refine hJump 2 (by decide) _ w ⟨hOrig, hWs, h1, i + 1, hi'N, hNz', by rw [hAdd], h0⟩ ?_
      rw [hAdd]; simp only [strncpyMu, BitVec.toNat_ofNat, W.bits,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at hMeas ⊢
      omega
    · have hi'Eq : i + 1 = n := by
        rw [hAdd] at hCond
        have hEq : nBv = BitVec.ofNat 64 (i + 1) := by simpa [bne_iff_ne] using hCond
        have hNat := congrArg BitVec.toNat hEq
        simp only [nBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
          Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at hNat; omega
      have hNzN : strncpyNoNulPrefix srcBs n := hi'Eq ▸ hNz'
      refine hJump 4 (by decide) _ w ⟨hOrig, hWs, h1, by omega, by omega, hNzN, rfl, h0⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 4: init j = 0 for full n-byte copy, br 5
    rcases hInv with ⟨hOrig, hWs, h1, hnPos, hnSrc, hNzN, rfl, h0⟩
    v4_vcgen
    · exact ⟨hOrig, hWs, h1, 0, hnPos, hnSrc, hNzN, rfl, by simpa using h0⟩
    · simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 5: full copy loop (no NUL in first n bytes)
    rcases hInv with ⟨hOrig, hWs, h1, j, hjN, hnSrc, hNzN, rfl, h0⟩
    have hjSrc : j < srcBs.length := by omega
    have hjDst : j < oldDst.length := by omega
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_erased (w := .w8) (s := ⟨1, j, 1⟩) rfl
      (resolves_origin1_w8 w dst src dq oldDst srcBs j hOrig hSrcNw hjSrc) hWs ?_
    rw [loadVal_w8_byte w 1 j srcBs h1 hjSrc]; wp_erased_pure
    refine wpOps_cons_store_shallow_erased (w := .w8) (s := ⟨0, j, 1⟩) rfl
      (writable_origin0_w8 w dst src dq oldDst srcBs j hOrig hDstNw hjDst)
      (resolves_origin0_w8 w dst src dq oldDst srcBs j hOrig hDstNw hjDst) hWs ?_
    wp_erased_pure
    let w' := w.storeVal .w8 ⟨0, j, 1⟩ (.int .w8 (srcBs[j]'hjSrc))
    have hOrig' : w'.origins = st0.origins := by simp [w', origins_storeVal, hOrig, st0]
    have hWs' : w'.WellSized :=
      wellSized_storeVal_origin0 w dst src dq oldDst srcBs j _ hOrig hWs hjDst
    have h1' : w'.bytes 1 = srcBs := by
      simp [w', MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, h1]
    have h0' : w'.bytes 0 = srcBs.take (j + 1) ++ oldDst.drop (j + 1) := by
      change spliceBytes (w.bytes 0) j 1 [srcBs[j]'hjSrc] = _
      rw [h0, spliceBytes_byte_step (srcBs.take j) oldDst j (srcBs[j]'hjSrc)
        (by rw [List.length_take]; omega),
        List.take_add_one, List.getElem?_eq_getElem hjSrc, Option.toList_some]
    have hAdd := bv64_add_one (by omega : j + 1 < 2 ^ 64)
    wp_erased_split hCond
    · have hUlt : j + 1 < n := by
        rw [hAdd] at hCond
        have hLtBv : (j + 1) % 2 ^ 64 < n % 2 ^ 64 := by simpa [nBv, BitVec.ult, W.bits] using hCond
        rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hn64] at hLtBv; exact hLtBv
      refine hJump 5 (by decide) _ w' ⟨hOrig', hWs', h1', j + 1, hUlt, hnSrc, hNzN, by rw [hAdd], h0'⟩ ?_
      rw [hAdd]; simp only [strncpyMu, BitVec.toNat_ofNat, W.bits,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)] at hMeas ⊢
      omega
    · have hjEq : j + 1 = n := by
        rw [hAdd] at hCond
        have hGeBv : n % 2 ^ 64 ≤ (j + 1) % 2 ^ 64 := by simpa [nBv, BitVec.ult, W.bits] using hCond
        rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hn64] at hGeBv; omega
      have hBuf : cStrncpyBufBytes srcBs n = srcBs.take n :=
        cStrncpyBufBytes_of_no_nul hnSrc fun t ht => by rcases hNzN t ht with ⟨_, hne⟩; exact hne
      rw [hjEq, ← hBuf] at h0'
      refine hJump 6 (by decide) _ w' ⟨hOrig', hWs', h1', rfl, h0'⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega

private theorem strncpy_step_blocks_7_to_11
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {dst src : BitVec 64} {dq : Dfrac} {oldDst srcBs : List (BitVec 8)} {n : Nat}
    (hn64 : n < 2 ^ 64) (hDstLen : n ≤ oldDst.length)
    (hDstNw : dst.toNat + oldDst.length ≤ 2 ^ 64) (hSrcNw : src.toNat + srcBs.length ≤ 2 ^ 64)
    {b : BlockId} (hb : b ∈ [7, 8, 9, 10, 11])
    {args : List Val} {w : MemState} {F : SepProp} {m : Nat}
    (hInv : strncpyT dst src dq oldDst srcBs n b args w)
    (hMeas : strncpyMu n b args = m)
    (hJump : ∀ b' ∈ strncpyBlocks, ∀ args' st',
      strncpyT dst src dq oldDst srcBs n b' args' st' → strncpyMu n b' args' < m →
      (Shallow.interp st' ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strncpy_l2 ab post post
          (fun out _ => onExit out) b' args') :
    (Shallow.interp w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strncpy_l2 ab post post
        (fun out _ => onExit out) b args := by
  let st0 := MemState.ofMutImmut dst oldDst src dq srcBs
  let nBv := BitVec.ofNat 64 n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · -- Block 7: first NUL at k < n; copyLen = min(n, k) = k; branch on k == 0
    rcases hInv with ⟨hOrig, hWs, h1, k, hFirst, rfl, h0⟩
    rcases hFirst with ⟨hkSrc, hkN, hNzK, hzk⟩
    have hNotUlt : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 k) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), decide_eq_false_iff_not]; omega
    wp_erased_steps; wp_erased_split hCond
    · simp only [L2.cmpPredInvert, hNotUlt, Bool.false_eq_true, ↓reduceIte] at hCond ⊢
      have hk0 : k = 0 := by
        have hEq := of_decide_eq_true (by simpa using hCond)
        have hNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hNat; omega
      subst hk0
      refine hJump 10 (by decide) _ w ⟨hOrig, hWs, h1, 0, ⟨hkSrc, hkN, hNzK, hzk⟩, rfl, by simpa using h0⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
    · simp only [L2.cmpPredInvert, hNotUlt, Bool.false_eq_true, ↓reduceIte] at hCond ⊢
      have hkPos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · exfalso; simp at hCond
        · exact h
      refine hJump 8 (by decide) _ w ⟨hOrig, hWs, h1, k, hkPos, ⟨hkSrc, hkN, hNzK, hzk⟩, rfl, h0⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 8: init j = 0 for k-byte prefix copy, br 9
    rcases hInv with ⟨hOrig, hWs, h1, k, hkPos, hFirst, rfl, h0⟩
    rcases hFirst with ⟨hkSrc, hkN, hNzK, hzk⟩
    v4_vcgen
    · exact ⟨hOrig, hWs, h1, k, 0, hkPos, ⟨hkSrc, hkN, hNzK, hzk⟩, rfl, by simpa using h0⟩
    · simp only [strncpyMu, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hMeas ⊢; omega
  · -- Block 9: prefix copy loop (0 ≤ j < k)
    rcases hInv with ⟨hOrig, hWs, h1, k, j, hjK, hFirst, rfl, h0⟩
    rcases hFirst with ⟨hkSrc, hkN, hNzK, hzk⟩
    have hjSrc : j < srcBs.length := by omega
    have hjDst : j < oldDst.length := by omega
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_erased (w := .w8) (s := ⟨1, j, 1⟩) rfl
      (resolves_origin1_w8 w dst src dq oldDst srcBs j hOrig hSrcNw hjSrc) hWs ?_
    rw [loadVal_w8_byte w 1 j srcBs h1 hjSrc]; wp_erased_pure
    refine wpOps_cons_store_shallow_erased (w := .w8) (s := ⟨0, j, 1⟩) rfl
      (writable_origin0_w8 w dst src dq oldDst srcBs j hOrig hDstNw hjDst)
      (resolves_origin0_w8 w dst src dq oldDst srcBs j hOrig hDstNw hjDst) hWs ?_
    wp_erased_pure
    let w' := w.storeVal .w8 ⟨0, j, 1⟩ (.int .w8 (srcBs[j]'hjSrc))
    have hOrig' : w'.origins = st0.origins := by simp [w', origins_storeVal, hOrig, st0]
    have hWs' : w'.WellSized :=
      wellSized_storeVal_origin0 w dst src dq oldDst srcBs j _ hOrig hWs hjDst
    have h1' : w'.bytes 1 = srcBs := by
      simp [w', MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, h1]
    have h0' : w'.bytes 0 = srcBs.take (j + 1) ++ oldDst.drop (j + 1) := by
      change spliceBytes (w.bytes 0) j 1 [srcBs[j]'hjSrc] = _
      rw [h0, spliceBytes_byte_step (srcBs.take j) oldDst j (srcBs[j]'hjSrc)
        (by rw [List.length_take]; omega),
        List.take_add_one, List.getElem?_eq_getElem hjSrc, Option.toList_some]
    have hAdd := bv64_add_one (by omega : j + 1 < 2 ^ 64)
    wp_erased_split hCond
    · have hUlt : j + 1 < k := by
        rw [hAdd] at hCond
        have hLtBv : (j + 1) % 2 ^ 64 < k % 2 ^ 64 := by simpa [BitVec.ult, W.bits] using hCond
        rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hLtBv
        exact hLtBv
      refine hJump 9 (by decide) _ w' ⟨hOrig', hWs', h1', k, j + 1, hUlt, ⟨hkSrc, hkN, hNzK, hzk⟩, by rw [hAdd], h0'⟩ ?_
      rw [hAdd]; simp only [strncpyMu, BitVec.toNat_ofNat, W.bits,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)] at hMeas ⊢
      omega
    · have hjEq : j + 1 = k := by
        rw [hAdd] at hCond
        have hGeBv : k % 2 ^ 64 ≤ (j + 1) % 2 ^ 64 := by simpa [BitVec.ult, W.bits] using hCond
        rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hGeBv
        omega
      rw [hjEq] at h0'
      refine hJump 10 (by decide) _ w' ⟨hOrig', hWs', h1', k, ⟨hkSrc, hkN, hNzK, hzk⟩, rfl, h0'⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 10: compute n - k, check n ≤ k (impossible since k < n), jump to blk 11
    rcases hInv with ⟨hOrig, hWs, h1, k, hFirst, rfl, h0⟩
    rcases hFirst with ⟨hkSrc, hkN, hNzK, hzk⟩
    have hSub := bv64_sub (Nat.le_of_lt hkN) hn64
    have hUge : BitVec.ule (BitVec.ofNat 64 k) nBv = true := by
      simp only [nBv, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), decide_eq_true_eq]; omega
    wp_erased_steps; wp_erased_split hCond
    · exfalso
      have hLeBv : n % 2 ^ 64 ≤ k % 2 ^ 64 := by simpa [nBv, BitVec.ule, W.bits] using hCond
      rw [Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hLeBv; omega
    · refine hJump 11 (by decide) _ w ⟨hOrig, hWs, h1, k, ⟨hkSrc, hkN, hNzK, hzk⟩,
        by rw [hSub, hUge], h0⟩ ?_
      simp only [strncpyMu] at hMeas ⊢; omega
  · -- Block 11: compute dst + k and count = n - k, jump to blk 12
    rcases hInv with ⟨hOrig, hWs, h1, k, hFirst, rfl, h0⟩
    rcases hFirst with ⟨hkSrc, hkN, hNzK, hzk⟩
    v4_vcgen
    · exact ⟨hOrig, hWs, h1, k, k, Nat.le_refl k, hkN, ⟨hkSrc, hkN, hNzK, hzk⟩, rfl, by simpa using h0⟩
    · simp only [strncpyMu, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)] at hMeas ⊢; omega

private theorem strncpy_step_block_12
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {dst src : BitVec 64} {dq : Dfrac} {oldDst srcBs : List (BitVec 8)} {n : Nat}
    (hn64 : n < 2 ^ 64) (hDstLen : n ≤ oldDst.length)
    (hDstNw : dst.toNat + oldDst.length ≤ 2 ^ 64)
    {args : List Val} {w : MemState} {F : SepProp} {m : Nat}
    (hInv : strncpyT dst src dq oldDst srcBs n 12 args w)
    (hMeas : strncpyMu n 12 args = m)
    (hJump : ∀ b' ∈ strncpyBlocks, ∀ args' st',
      strncpyT dst src dq oldDst srcBs n b' args' st' → strncpyMu n b' args' < m →
      (Shallow.interp st' ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strncpy_l2 ab post post
          (fun out _ => onExit out) b' args') :
    (Shallow.interp w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } strncpy_l2 ab post post
        (fun out _ => onExit out) 12 args := by
  let st0 := MemState.ofMutImmut dst oldDst src dq srcBs
  rcases hInv with ⟨hOrig, hWs, h1, k, p, hkp, hpN, hFirst, rfl, h0⟩
  rcases hFirst with ⟨hkSrc, hkN, hNzK, hzk⟩
  have hpDst : p < oldDst.length := by omega
  wp_erased_enter; wp_erased_pure
  refine wpOps_cons_store_shallow_erased (w := .w8) (s := ⟨0, p, 1⟩) rfl
    (writable_origin0_w8 w dst src dq oldDst srcBs p hOrig hDstNw hpDst)
    (resolves_origin0_w8 w dst src dq oldDst srcBs p hOrig hDstNw hpDst) hWs ?_
  wp_erased_pure
  let w' := w.storeVal .w8 ⟨0, p, 1⟩ (.int .w8 0#8)
  have hOrig' : w'.origins = st0.origins := by simp [w', origins_storeVal, hOrig, st0]
  have hWs' : w'.WellSized :=
    wellSized_storeVal_origin0 w dst src dq oldDst srcBs p _ hOrig hWs hpDst
  have h1' : w'.bytes 1 = srcBs := by
    simp [w', MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, h1]
  have h0' : w'.bytes 0 = (srcBs.take k ++ List.replicate (p + 1 - k) 0#8) ++ oldDst.drop (p + 1) := by
    change spliceBytes (w.bytes 0) p 1 [0#8] = _
    have hPrefLen : (srcBs.take k ++ List.replicate (p - k) 0#8).length = p := by
      simp [List.length_take]; omega
    rw [h0, spliceBytes_byte_step _ oldDst p 0#8 hPrefLen,
      List.append_assoc (srcBs.take k),
      show List.replicate (p - k) 0#8 ++ [0#8] = List.replicate (p + 1 - k) 0#8 by
        rw [show p + 1 - k = (p - k) + 1 by omega, List.replicate_succ']]
  have hPtrAdd : dst + BitVec.ofNat 64 p + 1#64 = dst + BitVec.ofNat 64 (p + 1) := by
    rw [BitVec.add_assoc, bv64_add_one (by omega : p + 1 < 2 ^ 64)]
  have hRemSub : BitVec.ofNat 64 (n - p) - 1#64 = BitVec.ofNat 64 (n - (p + 1)) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      bv64_sub (by omega : 1 ≤ n - p) (by omega : n - p < 2 ^ 64),
      show n - p - 1 = n - (p + 1) by omega]
  wp_erased_split hCond
  · have hp'N : p + 1 < n := by
      have hNe : BitVec.ofNat 64 (n - p) ≠ 1#64 := by simpa [bne_iff_ne] using hCond
      cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hpN) with
      | inl h => exact h
      | inr heq => exact absurd (show BitVec.ofNat 64 (n - p) = 1#64 by rw [show n - p = 1 by omega]) hNe
    refine hJump 12 (by decide) _ w' ⟨hOrig', hWs', h1', k, p + 1, by omega, hp'N,
      ⟨hkSrc, hkN, hNzK, hzk⟩, by rw [hPtrAdd, hRemSub], h0'⟩ ?_
    rw [hRemSub]; simp only [strncpyMu, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n - p < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n - (p + 1) < 2 ^ 64)] at hMeas ⊢
    omega
  · have hp'Eq : p + 1 = n := by
      have hEq : BitVec.ofNat 64 (n - p) = 1#64 := by simpa [bne_iff_ne] using hCond
      have hNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - p < 2 ^ 64)] at hNat; omega
    have hBuf := cStrncpyBufBytes_of_first_nul hkSrc hkN hNzK hzk
    rw [hp'Eq, ← hBuf] at h0'
    refine hJump 13 (by decide) _ w' ⟨hOrig', hWs', h1', rfl, h0'⟩ ?_
    simp only [strncpyMu] at hMeas ⊢; omega

private theorem strncpy_buf_padded_v4_fnSpecAt
    (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hn64 : n < 2 ^ 64) (hDstLen : n ≤ oldDst.length) (hSrcOk : strncpySrcOk srcBs n)
    (hDstNw : dst.toNat + oldDst.length ≤ 2 ^ 64) (hSrcNw : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true) :
    let st0 := MemState.ofMutImmut dst oldDst src dq srcBs
    let v4Spec := mkV4GprMemSpec 0 3 1 st0
      (fun xs => xs = [dst, src, BitVec.ofNat 64 n])
      (fun _ rs st' =>
        rs = [dst] ∧ st'.origins = st0.origins ∧
        st'.bytes 0 = cStrncpyBufBytes srcBs n ++ oldDst.drop n ∧ st'.bytes 1 = srcBs)
    CodeAtomLoaded atom pl ⊢
      FnSpecAt onExit (pl.atomAddr atom.id)
        (V4CallSpec.toCallSpec (CallSig.c 3 1 16 .sysv) v4Spec) := by
  intro st0 v4Spec
  let nBv := BitVec.ofNat 64 n
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  let pl' := constAtomAddrPlacement atom.id pl
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) envCtx strncpy_cc 16 .sysv strncpy_l2 :=
    strncpy_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (entails_emp_any _) (atomVeneersLoaded_of_noRelocs rfl))
  let pre0 : List Val → MemState → Prop := fun args st =>
    args = [.int .w64 dst, .int .w64 src, .int .w64 nBv] ∧ st = st0
  have hPack : ∀ args, v4Spec.pre args ⊢ ∃ₛ st : MemState, ⌜pre0 args st⌝ ∗ Shallow.interp st := by
    intro args; dsimp only [v4Spec, mkV4GprMemSpec]
    refine matchGprList_elim3
      (Q := fun vs => ∃ₛ st : MemState, ⌜pre0 vs st⌝ ∗ Shallow.interp st) fun p0 p1 p2 => ?_
    refine pure_sepConj_elim_left fun hEq => ?_
    injection hEq with h0 h1; injection h1 with h1 h2; injection h2 with h2 _; subst p0 p1 p2
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_
      (sepExists_intro (fun st => ⌜pre0 [.int .w64 dst, .int .w64 src, .int .w64 nBv] st⌝ ∗ Shallow.interp st) st0)
    exact sepConj_mono_left _ (pure_intro ⟨rfl, rfl⟩)
  refine fnSpecAt_of_cfgTable_mem_abiNoTpidr_noAllocas
    (pre := pre0) strncpyBlocks
    (fun _ _ _ => strncpyT dst src dq oldDst srcBs n)
    (fun _ _ _ b args _ => strncpyMu n b args)
    (callConvToCallSig?_tplCc3_1 16)
    hLower hPack (by decide) (fun _ _ _ ⟨hA, hSt⟩ => by
      subst hSt; exact ⟨rfl, MemState.wellSized_ofMutImmut dst oldDst src dq srcBs, rfl, hA, rfl⟩) ?_
  intro args0 ab stInit ⟨hArgs0, hStInit⟩ b hb args w F m hInv hMeas hJump
  have hPhase : b ∈ [0, 1, 2, 3, 4, 5] ∨ b ∈ [7, 8, 9, 10, 11] ∨ b = 12 ∨ b = 6 ∨ b = 13 := by
    simp only [strncpyBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  rcases hPhase with hb1 | hb2 | rfl | rfl | rfl
  · exact strncpy_step_blocks_0_to_5 hn64 hDstLen hSrcOk hDstNw hSrcNw hb1 hInv hMeas hJump
  · exact strncpy_step_blocks_7_to_11 hn64 hDstLen hDstNw hSrcNw hb2 hInv hMeas hJump
  · exact strncpy_step_block_12 hn64 hDstLen hDstNw hInv hMeas hJump
  · rcases hInv with ⟨hOrig, hWs, h1, rfl, h0⟩
    v4_vcgen
    subst hArgs0 hStInit
    dsimp only [v4Spec, mkV4GprMemSpec, mkV4GprSpec, matchGprList]
    refine Entails.trans (sepConj_elim_left _ F) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_ (sepExists_intro _ w)
    exact sepConj_mono_left _ (pure_intro ⟨rfl, hOrig, h0, h1⟩)
  · rcases hInv with ⟨hOrig, hWs, h1, rfl, h0⟩
    v4_vcgen
    subst hArgs0 hStInit
    dsimp only [v4Spec, mkV4GprMemSpec, mkV4GprSpec, matchGprList]
    refine Entails.trans (sepConj_elim_left _ F) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]
    refine Entails.trans ?_ (sepExists_intro _ w)
    exact sepConj_mono_left _ (pure_intro ⟨rfl, hOrig, h0, h1⟩)

theorem strncpy_buf_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyBufPaddedSpec dst src dq oldDst srcBs n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
        n ≤ oldDst.length ∧ strncpySrcOk srcBs n ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
        src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq srcBs))
    (by dsimp only [strncpyBufPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hn64, hDstLen, hSrcOk, hDstNw, hSrcNw⟩ => ?_
  have hAbi := abiCallOk_of_fnSpecAt (strncpy_buf_padded_v4_fnSpecAt onExit atom pl dst src dq
    oldDst srcBs n hn64 hDstLen hSrcOk hDstNw hSrcNw hMatch)
  refine Reaches.conseq ?_ (fun pc' => ?_) (hAbi rb 16 hsp (Nat.le_refl 16))
  · have hReadArgs : (CallSig.c 3 1 16 .sysv).readArgs rb = [.gpr rb.x0, .gpr rb.x1, .gpr rb.x2] := rfl
    dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, mkV4GprMemSpec, mkV4GprSpec]
    rw [hReadArgs]
    simp only [List.map, abiValToValExact, matchGprList, hx0, hx1, hx2, interp_ofMutImmut]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro trivial)) ?_; sep_perm
  · dsimp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, mkV4GprMemSpec, mkV4GprSpec,
      strncpyBufPaddedSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hReadRets : (CallSig.c 3 1 16 .sysv).readRets rb' = [.gpr rb'.x0] := rfl
    rw [hReadRets]; simp only [List.map, abiValToValExact, matchGprList]
    refine sepExists_elim fun st' => pure_sepConj_elim_left fun ⟨hRet, hOrig', h0', h1'⟩ => ?_
    have hRx0 : rb'.x0 = dst := by injection hRet
    rw [interp_ofMutImmut_state st' dst src dq oldDst _ _ hOrig' h0' h1']
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]; exact sepConj_mono_left _ (pure_intro hRx0)

theorem strncpy_buf_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyBufPaddedSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_padded_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst srcBs n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_buf_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufPaddedSpec dst src dq oldDst srcBs n) := by
  rw [hsym]; exact (strncpy_buf_padded_codeAtom_ok onExit atom pl dst src dq oldDst srcBs n hMatch).mono_ctx hcode

theorem strncpy_buf_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufPaddedSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_padded_codeAtom_sym_ok hsym hcode dst src dq oldDst srcBs n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyBufSpec dst src dq oldDst srcBs n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ oldDst.length = n ∧ n ≤ srcBs.length⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq srcBs))
    (by dsimp only [strncpyBufSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hDstEq, hSrcLe⟩ => ?_
  have hDrop : oldDst.drop n = [] := List.drop_eq_nil_of_le (by omega)
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strncpy_buf_padded_codeAtom_ok onExit atom pl dst src dq oldDst srcBs n hMatch rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strncpyBufPaddedSpec]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (ptsTo_n_lt_2_64 (n := n) (by omega)) ptsTo_noWrap)))) ?_
    refine Entails.trans (Q := ⌜n < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
        ⌜src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq srcBs)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hn64, hDstNw⟩ => pure_sepConj_elim_left fun hSrcNw => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
      n ≤ oldDst.length ∧ strncpySrcOk srcBs n ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + srcBs.length ≤ 2 ^ 64)
      ⟨hx0, hx1, hx2, hn64, by omega, Or.inl hSrcLe, hDstNw, hSrcNw⟩)) ?_; sep_perm
  · dsimp only [strncpyBufPaddedSpec, strncpyBufSpec]; rw [hDrop, List.append_nil]; exact Entails.refl _

theorem strncpy_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyBufSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst srcBs n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_buf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufSpec dst src dq oldDst srcBs n) := by
  rw [hsym]; exact (strncpy_buf_codeAtom_ok onExit atom pl dst src dq oldDst srcBs n hMatch).mono_ctx hcode

theorem strncpy_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_codeAtom_sym_ok hsym hcode dst src dq oldDst srcBs n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyPaddedSpec dst src dq oldDst s srcTail n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by dsimp only [strncpyPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hNoNul, hDstLen⟩ => ?_
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strncpy_buf_padded_codeAtom_ok onExit atom pl dst src dq oldDst (s ++ 0#8 :: srcTail) n hMatch
      rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strncpyBufPaddedSpec]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (ptsTo_n_lt_2_64 hDstLen) ptsTo_noWrap)))) ?_
    refine Entails.trans (Q := ⌜n < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
        ⌜src.toNat + (s ++ 0#8 :: srcTail).length ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hn64, hDstNw⟩ => pure_sepConj_elim_left fun hSrcNw => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
      n ≤ oldDst.length ∧ strncpySrcOk (s ++ 0#8 :: srcTail) n ∧
      dst.toNat + oldDst.length ≤ 2 ^ 64 ∧ src.toNat + (s ++ 0#8 :: srcTail).length ≤ 2 ^ 64)
      ⟨hx0, hx1, hx2, hn64, hDstLen, strncpySrcOk_of_nulTerm s srcTail n, hDstNw, hSrcNw⟩)) ?_; sep_perm
  · dsimp only [strncpyBufPaddedSpec, strncpyPaddedSpec]
    rw [cStrncpyBufBytes_nulTerm_eq s srcTail n hNoNul]; exact Entails.refl _

theorem strncpy_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyPaddedSpec dst src dq oldDst s srcTail n) :=
  strncpy_padded_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst s srcTail n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyPaddedSpec dst src dq oldDst s srcTail n) := by
  rw [hsym]; exact (strncpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail n hMatch).mono_ctx hcode

theorem strncpy_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyPaddedSpec dst src dq oldDst s srcTail n) :=
  strncpy_padded_codeAtom_sym_ok hsym hcode dst src dq oldDst s srcTail n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpySpec dst src dq oldDst s n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ oldDst.length = n⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])))
    (by dsimp only [strncpySpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hNoNul, hLen⟩ => ?_
  have hDrop : oldDst.drop n = [] := List.drop_eq_nil_of_le (by omega)
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strncpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s [] n hMatch rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strncpyPaddedSpec]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length)
      ⟨hx0, hx1, hx2, hNoNul, by omega⟩)) ?_; sep_perm
  · dsimp only [strncpyPaddedSpec, strncpySpec]; rw [hDrop, List.append_nil]; exact Entails.refl _

theorem strncpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpySpec dst src dq oldDst s n) :=
  strncpy_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst s n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpySpec dst src dq oldDst s n) := by
  rw [hsym]; exact (strncpy_codeAtom_ok onExit atom pl dst src dq oldDst s n hMatch).mono_ctx hcode

theorem strncpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpySpec dst src dq oldDst s n) :=
  strncpy_codeAtom_sym_ok hsym hcode dst src dq oldDst s n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ dstLen⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by dsimp only [strncpyUninitPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hNoNul, hDstLen⟩ => ?_
  refine Reaches.conseq (P' := ⌜n < 2 ^ 64 ∧ dst.toNat + dstLen ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (ptsToUninit_n_lt_2_64 hDstLen))))) (by sep_perm))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨_, hDstNw⟩ => ?_
  have hSplit : ptsToUninit dst dstLen = (ptsToUninit dst n ∗
      ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n)) := by
    rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hDstLen]
  refine Reaches.conseq (P' := ptsToUninit dst n ∗
      (ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n) ∗
        CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by rw [hSplit]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.materialize_uninit dst n fun oldDst hOldLen => ?_
  have hDrop : oldDst.drop n = [] := List.drop_eq_nil_of_le (by omega)
  have hPad := (strncpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail n hMatch).frame
    (ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n))
  refine Reaches.conseq ?_ (fun pc' => ?_) (hPad rb 16 hsp (Nat.le_refl 16))
  · dsimp only [AbiSpec.frame, strncpyPaddedSpec]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length)
      ⟨hx0, hx1, hx2, hNoNul, by omega⟩)) ?_; sep_perm
  · dsimp only [AbiSpec.frame, strncpyPaddedSpec, strncpyUninitPaddedSpec]
    rw [hDrop, List.append_nil]; refine sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)

theorem strncpy_uninit_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) :=
  strncpy_uninit_padded_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq dstLen s srcTail n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) := by
  rw [hsym]; exact (strncpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq dstLen s srcTail n hMatch).mono_ctx hcode

theorem strncpy_uninit_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) :=
  strncpy_uninit_padded_codeAtom_sym_ok hsym hcode dst src dq dstLen s srcTail n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyUninitSpec dst src dq s n) := by
  refine AbiCallOk.conseq (spec := strncpyUninitPaddedSpec dst src dq n s [] n)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (strncpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq n s [] n hMatch)
  · dsimp only [strncpyUninitSpec, strncpyUninitPaddedSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hNoNul⟩ => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]; exact sepConj_mono (pure_intro ⟨hx0, hx1, hx2, hNoNul, Nat.le_refl _⟩) (Entails.refl _)
  · dsimp only [strncpyUninitPaddedSpec, strncpyUninitSpec]; rw [Nat.sub_self, ptsToUninit_zero]; sep_perm

theorem strncpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyUninitSpec dst src dq s n) :=
  strncpy_uninit_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq s n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitSpec dst src dq s n) := by
  rw [hsym]; exact (strncpy_uninit_codeAtom_ok onExit atom pl dst src dq s n hMatch).mono_ctx hcode

theorem strncpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitSpec dst src dq s n) :=
  strncpy_uninit_codeAtom_sym_ok hsym hcode dst src dq s n (matchesNoRelocAtom_strncpyAtomOf id)

end VerifiedLibraries.Musl
