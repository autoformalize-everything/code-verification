/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
meta import ProofLib
meta import GeneratedLean.CryptoAtoms

/-!
# Initial 16-Round & Inner 4-Iteration Steppers for `aarch64_sha3::compress` (`Compress512HwLoop`)

Verifies the initial 16-round block (`0x64 .. 0x1ac`, split at `0x12c`) and the 4-iteration
inner loop (`0x1ac .. 0x330`, split at `0x26c`) of
`_RNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compress` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom
  lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs (
  simdRev64 simdAdd2D simdExt8 sha512H sha512Su0
  sha512DoubleRound sha512SchedStep sha512KPair armv8Sha512InnerIter armv8Sha512Block128
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase (
  zipSimdLanes_add64_eq_simdAdd2D truncate128_append_shr64_eq_simdExt8
  simdAdd2D_kPair_left simdAdd2D_sha512H_left simdAdd2D_simdExt8_right
  legacyRange8_size forIn_range8_rev64_eq_rev64 rev64_pair_truncate_eq_simdRev64
  Sha512IterKAt Sha512AllIterK setSha512WorkSimd setKPairConsts
)

/-! ## 1. Inner-Loop Halves (`0x1ac .. 0x26c` & `0x26c .. 0x32c`) & 4-Iteration Unrolling -/

private def innerHalf1Spec (iter : Nat) (ab0 cd0 ef0 gh0 : BitVec 128)
    (s : Vector (BitVec 128) 8) :
    (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) ×
    (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) :=
  let base := 8 * (iter + 1)
  let s0 := sha512SchedStep s[0] s[1] s[4] s[5] s[7]
  let (ab1, cd1, ef1, gh1) := sha512DoubleRound ab0 cd0 ef0 gh0 (simdAdd2D s0 (sha512KPair (base + 0)))
  let s1 := sha512SchedStep s[1] s[2] s[5] s[6] s0
  let (ab2, cd2, ef2, gh2) := sha512DoubleRound ab1 cd1 ef1 gh1 (simdAdd2D s1 (sha512KPair (base + 1)))
  let s2 := sha512SchedStep s[2] s[3] s[6] s[7] s1
  let (ab3, cd3, ef3, gh3) := sha512DoubleRound ab2 cd2 ef2 gh2 (simdAdd2D s2 (sha512KPair (base + 2)))
  let s3 := sha512SchedStep s[3] s[4] s[7] s0 s2
  let s4 := sha512SchedStep s[4] s[5] s0 s1 s3
  ((ab3, cd3, ef3, gh3), (s0, s1, s2, s3, s4))

private def innerHalf2Spec (iter : Nat)
    (ab3 cd3 ef3 gh3 s0 s1 s2 s3 s4 s5_in s6_in s7_in : BitVec 128) :
    (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) × Vector (BitVec 128) 8 :=
  let base := 8 * (iter + 1)
  let (ab4, cd4, ef4, gh4) := sha512DoubleRound ab3 cd3 ef3 gh3 (simdAdd2D s3 (sha512KPair (base + 3)))
  let (ab5, cd5, ef5, gh5) := sha512DoubleRound ab4 cd4 ef4 gh4 (simdAdd2D s4 (sha512KPair (base + 4)))
  let s5 := sha512SchedStep s5_in s6_in s1 s2 s4
  let (ab6, cd6, ef6, gh6) := sha512DoubleRound ab5 cd5 ef5 gh5 (simdAdd2D s5 (sha512KPair (base + 5)))
  let s6 := sha512SchedStep s6_in s7_in s2 s3 s5
  let (ab7, cd7, ef7, gh7) := sha512DoubleRound ab6 cd6 ef6 gh6 (simdAdd2D s6 (sha512KPair (base + 6)))
  let s7 := sha512SchedStep s7_in s0 s3 s4 s6
  let (ab8, cd8, ef8, gh8) := sha512DoubleRound ab7 cd7 ef7 gh7 (simdAdd2D s7 (sha512KPair (base + 7)))
  ((ab8, cd8, ef8, gh8), #v[s0, s1, s2, s3, s4, s5, s6, s7])

attribute [local irreducible] sha512DoubleRound sha512SchedStep simdAdd2D sha512KPair in
private theorem innerHalf12_eq (iter : Nat) (ab0 cd0 ef0 gh0 : BitVec 128)
    (s : Vector (BitVec 128) 8)
    {ab3 cd3 ef3 gh3 s0 s1 s2 s3 s4 : BitVec 128}
    (h1 : innerHalf1Spec iter ab0 cd0 ef0 gh0 s = ((ab3, cd3, ef3, gh3), (s0, s1, s2, s3, s4))) :
    innerHalf2Spec iter ab3 cd3 ef3 gh3 s0 s1 s2 s3 s4 s[5] s[6] s[7] =
      armv8Sha512InnerIter iter ((ab0, cd0, ef0, gh0), s) := by
  unfold innerHalf1Spec at h1; unfold armv8Sha512InnerIter innerHalf2Spec; dsimp only [] at h1 ⊢
  rcases hr1 : sha512DoubleRound ab0 cd0 ef0 gh0 _ with ⟨ab1, cd1, ef1, gh1⟩; rw [hr1] at h1
  rcases hr2 : sha512DoubleRound ab1 cd1 ef1 gh1 _ with ⟨ab2, cd2, ef2, gh2⟩; rw [hr2] at h1
  rcases hr3 : sha512DoubleRound ab2 cd2 ef2 gh2 _ with ⟨ab3', cd3', ef3', gh3'⟩; rw [hr3] at h1
  simp only [Prod.mk.injEq] at h1
  rcases h1 with ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩; rfl

abbrev sha512Atom := rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom
abbrev sha512KAtom := lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
abbrev sha512Reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (off : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  Reaches onExit (pl.atomAddr sha512Atom.id + off) (CodeAtomLoaded sha512Atom pl ∗ P) post

private abbrev kPairPts (ptr : BitVec 64) (idx : Nat) : SepProp :=
  ptsTo ptr .discarded (Arm64.leBytes128 (sha512KPair idx) ++ Arm64.leBytes128 (sha512KPair (idx + 1)))

section Loop
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

attribute [local irreducible]
  simdAdd2D simdExt8 simdRev64 sha512KPair
  Arm64.evalCryptoSha512Reg2 Arm64.evalCryptoSha512Reg3 in
private theorem aarch64_sha3_inner_half1 (iter : Nat) (kPtr x10Val : BitVec 64)
    (ab0 cd0 ef0 gh0 : BitVec 128) (s : Vector (BitVec 128) 8)
    {ab3 cd3 ef3 gh3 s0 s1 s2 s3 s4 : BitVec 128}
    (h1 : innerHalf1Spec iter ab0 cd0 ef0 gh0 s = ((ab3, cd3, ef3, gh3), (s0, s1, s2, s3, s4)))
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ (v9m v10m v12m v13m v30m : BitVec 128),
      let base := 8 * (iter + 1)
      let wk3 := simdAdd2D s3 (sha512KPair (base + 3))
      sha512Reaches onExit pl 0x26c#64
        (regsOwn { rb with
           x10 := x10Val + 1#64, x11 := kPtr + 112#64, pstate := AtomSep.addPState x10Val 1#64,
           simd := { rb.simd with
             v8 := ef3, v9 := v9m, v10 := v10m, v11 := gh3, v12 := v12m, v13 := v13m,
             v20 := s0, v21 := s1, v22 := s2, v23 := s3, v24 := s4,
             v25 := sha512Su0 s[5] s[6], v26 := sha512Su0 s[6] s[7], v27 := sha512Su0 s[7] s0,
             v28 := simdAdd2D (simdExt8 wk3 wk3) gh3, v29 := ab3, v30 := v30m, v31 := cd3 } } ∗
         kPairPts kPtr (base + 0) ∗ kPairPts (kPtr + 32#64) (base + 2) ∗ R) post) :
    sha512Reaches onExit pl 0x1ac#64
      (regsOwn { rb with
         x10 := x10Val, x11 := kPtr + 112#64,
         simd := setSha512WorkSimd rb.simd ab0 cd0 ef0 gh0 s } ∗
       kPairPts kPtr (8 * (iter + 1) + 0) ∗ kPairPts (kPtr + 32#64) (8 * (iter + 1) + 2) ∗ R) post := by
  dsimp only [sha512Reaches, sha512Atom, kPairPts, setSha512WorkSimd]
  sym_chunk_steps (chunk := 10) to 0x26c
  dsimp (config := { zetaDelta := true }) only []
  simp only [zipSimdLanes_add64_eq_simdAdd2D, truncate128_append_shr64_eq_simdExt8,
    simdAdd2D_kPair_left, simdAdd2D_sha512H_left]
  sym_bind_regs rbCur
  have hk := hcont rbCur.simd.v9 rbCur.simd.v10 rbCur.simd.v12 rbCur.simd.v13 rbCur.simd.v30
  unfold innerHalf1Spec at h1; dsimp only [sha512DoubleRound, sha512SchedStep] at h1
  simp only [Prod.mk.injEq] at h1
  rcases h1 with ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  dsimp (config := { zetaDelta := true }) only [sha512Reaches, sha512Atom, kPairPts] at hk ⊢
  exact Reaches.mono_pre (by sep_perm) hk

attribute [local irreducible]
  simdAdd2D simdExt8 simdRev64 sha512KPair
  Arm64.evalCryptoSha512Reg2 Arm64.evalCryptoSha512Reg3 in
private theorem aarch64_sha3_inner_half2 (iter : Nat) (kPtr : BitVec 64)
    (ab3 cd3 ef3 gh3 s0 s1 s2 s3 s4 s5_in s6_in s7_in : BitVec 128)
    (v9m v10m v12m v13m v30m : BitVec 128)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ (v8' v9' v10' v11' v12' v13' : BitVec 128),
      let base := 8 * (iter + 1)
      let out2 := innerHalf2Spec iter ab3 cd3 ef3 gh3 s0 s1 s2 s3 s4 s5_in s6_in s7_in
      sha512Reaches onExit pl 0x32c#64
        (regsOwn { rb with
           x11 := kPtr + 240#64,
           simd := setSha512WorkSimd
             { rb.simd with v8 := v8', v9 := v9', v10 := v10', v11 := v11', v12 := v12', v13 := v13' }
             out2.1.1 out2.1.2.1 out2.1.2.2.1 out2.1.2.2.2 out2.2 } ∗
         kPairPts (kPtr + 64#64) (base + 4) ∗ kPairPts (kPtr + 96#64) (base + 6) ∗ R) post) :
    let base := 8 * (iter + 1)
    let wk3 := simdAdd2D s3 (sha512KPair (base + 3))
    sha512Reaches onExit pl 0x26c#64
      (regsOwn { rb with
         x11 := kPtr + 112#64,
         simd := { rb.simd with
           v8 := ef3, v9 := v9m, v10 := v10m, v11 := gh3, v12 := v12m, v13 := v13m,
           v20 := s0, v21 := s1, v22 := s2, v23 := s3, v24 := s4,
           v25 := sha512Su0 s5_in s6_in, v26 := sha512Su0 s6_in s7_in, v27 := sha512Su0 s7_in s0,
           v28 := simdAdd2D (simdExt8 wk3 wk3) gh3, v29 := ab3, v30 := v30m, v31 := cd3 } } ∗
       kPairPts (kPtr + 64#64) (base + 4) ∗ kPairPts (kPtr + 96#64) (base + 6) ∗ R) post := by
  dsimp only [sha512Reaches, sha512Atom, kPairPts]
  sym_chunk_steps (chunk := 10) to 0x32c
  dsimp (config := { zetaDelta := true }) only []
  simp only [zipSimdLanes_add64_eq_simdAdd2D, truncate128_append_shr64_eq_simdExt8,
    BitVec.or_self, simdAdd2D_kPair_left, simdAdd2D_sha512H_left]
  sym_bind_regs rbCur
  have hk := hcont rbCur.simd.v8 rbCur.simd.v9 rbCur.simd.v10
    rbCur.simd.v11 rbCur.simd.v12 rbCur.simd.v13
  dsimp (config := { zetaDelta := true }) only [sha512Reaches, sha512Atom, kPairPts,
    innerHalf2Spec, sha512DoubleRound, sha512SchedStep, setSha512WorkSimd] at hk ⊢
  simp only [Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ] at hk
  exact Reaches.mono_pre (by sep_perm) hk

attribute [local irreducible]
  armv8Sha512InnerIter innerHalf1Spec innerHalf2Spec
  sha512DoubleRound sha512SchedStep simdAdd2D simdExt8 simdRev64 sha512KPair
  Arm64.evalCryptoSha512Reg2 Arm64.evalCryptoSha512Reg3 in
/-- One 96-instruction inner body (`0x1ac` up to `0x32c`) of `aarch64_sha3::compress`. -/
theorem aarch64_sha3_inner_body (iter : Nat) (kPtr x10Val : BitVec 64)
    (ab cd ef gh : BitVec 128) (s : Vector (BitVec 128) 8)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ (v8' v9' v10' v11' v12' v13' : BitVec 128),
      let out := armv8Sha512InnerIter iter ((ab, cd, ef, gh), s)
      sha512Reaches onExit pl 0x32c#64
        (regsOwn { rb with
           x10 := x10Val + 1#64, x11 := kPtr + 240#64,
           pstate := AtomSep.addPState x10Val 1#64,
           simd := setSha512WorkSimd
             { rb.simd with v8 := v8', v9 := v9', v10 := v10', v11 := v11', v12 := v12', v13 := v13' }
             out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2 out.2 } ∗
         Sha512IterKAt kPtr iter ∗ R) post) :
    sha512Reaches onExit pl 0x1ac#64
      (regsOwn { rb with
         x10 := x10Val, x11 := kPtr + 112#64,
         simd := setSha512WorkSimd rb.simd ab cd ef gh s } ∗
       Sha512IterKAt kPtr iter ∗ R) post := by
  rcases h1 : innerHalf1Spec iter ab cd ef gh s with ⟨⟨ab3, cd3, ef3, gh3⟩, ⟨s0, s1, s2, s3, s4⟩⟩
  have h12 := innerHalf12_eq iter ab cd ef gh s h1
  let b := 8 * (iter + 1)
  refine Reaches.mono_pre (by dsimp only [Sha512IterKAt, kPairPts]; sep_perm)
    (aarch64_sha3_inner_half1 iter kPtr x10Val ab cd ef gh s h1 rb
      (kPairPts (kPtr + 64#64) (b + 4) ∗ kPairPts (kPtr + 96#64) (b + 6) ∗ R) post ?_)
  intro v9m v10m v12m v13m v30m; dsimp only []
  let rbMid : MachineRegs := { rb with x10 := x10Val + 1#64, pstate := AtomSep.addPState x10Val 1#64 }
  have h2 := @aarch64_sha3_inner_half2 onExit pl iter kPtr ab3 cd3 ef3 gh3
    s0 s1 s2 s3 s4 s[5] s[6] s[7] v9m v10m v12m v13m v30m rbMid
    (kPairPts kPtr (b + 0) ∗ kPairPts (kPtr + 32#64) (b + 2) ∗ R) post
  dsimp only [rbMid, b] at h2
  refine Reaches.mono_pre (by sep_perm) (h2 ?_)
  intro v8' v9' v10' v11' v12' v13'
  have hk := hcont v8' v9' v10' v11' v12' v13'
  dsimp only [Sha512IterKAt, kPairPts, rbMid] at hk ⊢
  rw [h12]; exact Reaches.mono_pre (by sep_perm) hk

attribute [local irreducible] armv8Sha512InnerIter sha512KPair in
private theorem aarch64_sha3_inner_step (iter : Nat) (kPtr x10Val x10Next : BitVec 64)
    (hnext : x10Val + 1#64 = x10Next) (hbr_t : x10Val.toNat + 1 < 2 ^ 64)
    (st : (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) × Vector (BitVec 128) 8)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ (v8' v9' v10' v11' v12' v13' : BitVec 128),
      let out := armv8Sha512InnerIter iter st
      sha512Reaches onExit pl 0x1ac#64
        (regsOwn { rb with
           x10 := x10Next, x11 := (kPtr + 128#64) + 112#64,
           pstate := AtomSep.addPState x10Val 1#64,
           simd := setSha512WorkSimd
             { rb.simd with v8 := v8', v9 := v9', v10 := v10', v11 := v11', v12 := v12', v13 := v13' }
             out.1.1 out.1.2.1 out.1.2.2.1 out.1.2.2.2 out.2 } ∗
         Sha512IterKAt kPtr iter ∗ R) post) :
    sha512Reaches onExit pl 0x1ac#64
      (regsOwn { rb with
         x10 := x10Val, x11 := kPtr + 112#64,
         simd := setSha512WorkSimd rb.simd st.1.1 st.1.2.1 st.1.2.2.1 st.1.2.2.2 st.2 } ∗
       Sha512IterKAt kPtr iter ∗ R) post := by
  refine aarch64_sha3_inner_body iter kPtr x10Val st.1.1 st.1.2.1 st.1.2.2.1 st.1.2.2.2 st.2 rb R post ?_
  intro v8' v9' v10' v11' v12' v13'; dsimp only [sha512Reaches, sha512Atom, setSha512WorkSimd]
  sym_branch hbr
  · rw [hnext, show kPtr + 240#64 = (kPtr + 128#64) + 112#64 by
        simp only [AtomSep.atomAddr_add_off_add]]
    exact hcont v8' v9' v10' v11' v12' v13'
  · exfalso; rw [decide_eq_false_iff_not] at hbr; omega

local macro "sha512_iter_step " i:num "," offPrev:term "," offCur:term "," xCur:term "," xNext:term ","
    stPrev:term "," stNext:ident "," rbPrev:ident "," rbNext:ident "," rest:term "," rb0:ident "," kId:ident "," postId:ident : tactic =>
  `(tactic| (
    refine Reaches.mono_pre (by
        dsimp only [$rbPrev:ident, $kId:ident]
        rw [show ($offPrev) + 128#64 = $offCur by simp only [AtomSep.atomAddr_add_off_add]]
        sep_perm)
      (aarch64_sha3_inner_step $i ($offCur) $xCur $xNext rfl (by decide) $stPrev $rbPrev ($rest) $postId ?_)
    intro v8 v9 v10 v11 v12 v13
    let $stNext := armv8Sha512InnerIter $i $stPrev
    let $rbNext : MachineRegs := { $rb0 with
      pstate := AtomSep.addPState $xCur 1#64,
      simd := { ($rb0).simd with v8 := v8, v9 := v9, v10 := v10, v11 := v11, v12 := v12, v13 := v13 } }))

attribute [local irreducible] armv8Sha512InnerIter sha512KPair in
theorem aarch64_sha3_inner_4iters (ab8 cd8 ef8 gh8 : BitVec 128) (sInit : Vector (BitVec 128) 8)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ (v8' v9' v10' v11' v12' v13' : BitVec 128),
      let st1 := armv8Sha512InnerIter 0 ((ab8, cd8, ef8, gh8), sInit)
      let st2 := armv8Sha512InnerIter 1 st1
      let st3 := armv8Sha512InnerIter 2 st2
      let st4 := armv8Sha512InnerIter 3 st3
      sha512Reaches onExit pl 0x330#64
        (regsOwn { rb with
           x10 := 0#64, x11 := pl.atomAddr sha512KAtom.id + 752#64,
           pstate := AtomSep.addPState 0xffffffffffffffff#64 1#64,
           simd := setSha512WorkSimd
             { rb.simd with v8 := v8', v9 := v9', v10 := v10', v11 := v11', v12 := v12', v13 := v13' }
             st4.1.1 st4.1.2.1 st4.1.2.2.1 st4.1.2.2.2 st4.2 } ∗
         Sha512AllIterK pl ∗ R) post) :
    sha512Reaches onExit pl 0x1ac#64
      (regsOwn { rb with
         x10 := 0xfffffffffffffffc#64, x11 := pl.atomAddr sha512KAtom.id + 240#64,
         simd := setSha512WorkSimd rb.simd ab8 cd8 ef8 gh8 sInit } ∗
       Sha512AllIterK pl ∗ R) post := by
  let base := pl.atomAddr sha512KAtom.id
  let k (i : Nat) := Sha512IterKAt (base + BitVec.ofNat 64 (128 * (i + 1))) i
  refine Reaches.mono_pre
    (by dsimp only [Sha512AllIterK, k]; rw [show base + 240#64 = (base + 128#64) + 112#64 by
          simp only [AtomSep.atomAddr_add_off_add]]; sep_perm)
    (aarch64_sha3_inner_step 0 (base + 128#64) 0xfffffffffffffffc#64 0xfffffffffffffffd#64
      rfl (by decide) ((ab8, cd8, ef8, gh8), sInit) rb (k 1 ∗ k 2 ∗ k 3 ∗ R) post ?_)
  intro v8_0 v9_0 v10_0 v11_0 v12_0 v13_0
  let st1 := armv8Sha512InnerIter 0 ((ab8, cd8, ef8, gh8), sInit)
  let rb1 : MachineRegs := { rb with
    pstate := AtomSep.addPState 0xfffffffffffffffc#64 1#64,
    simd := { rb.simd with v8 := v8_0, v9 := v9_0, v10 := v10_0, v11 := v11_0, v12 := v12_0, v13 := v13_0 } }
  sha512_iter_step 1, base + 128#64, base + 256#64, 0xfffffffffffffffd#64, 0xfffffffffffffffe#64,
    st1, st2, rb1, rb2, k 0 ∗ k 2 ∗ k 3 ∗ R, rb, k, post
  sha512_iter_step 2, base + 256#64, base + 384#64, 0xfffffffffffffffe#64, 0xffffffffffffffff#64,
    st2, st3, rb2, rb3, k 0 ∗ k 1 ∗ k 3 ∗ R, rb, k, post
  refine Reaches.mono_pre (by dsimp only [rb3, k]; rw [show (base + 384#64) + 128#64 = base + 512#64 by
        simp only [AtomSep.atomAddr_add_off_add]]; sep_perm)
    (aarch64_sha3_inner_body 3 (base + 512#64) 0xffffffffffffffff#64
      st3.1.1 st3.1.2.1 st3.1.2.2.1 st3.1.2.2.2 st3.2 rb3 (k 0 ∗ k 1 ∗ k 2 ∗ R) post ?_)
  intro v8_3 v9_3 v10_3 v11_3 v12_3 v13_3; dsimp only [sha512Reaches, sha512Atom, setSha512WorkSimd, rb3]; sym_branch
  have hk := hcont v8_3 v9_3 v10_3 v11_3 v12_3 v13_3
  dsimp only [sha512Reaches, sha512Atom, Sha512AllIterK, setSha512WorkSimd, k] at hk ⊢
  rw [show (0xffffffffffffffff#64 + 1#64 : BitVec 64) = 0#64 from rfl,
      show (base + 512#64) + 240#64 = base + 752#64 by simp only [AtomSep.atomAddr_add_off_add]]
  exact Reaches.mono_pre (by sep_perm) hk

/-! ## 2. Initial 16-Round Block (`0x64 .. 0x1ac`) Split at `0x12c` -/

def initHalf1Spec (ab0 cd0 ef0 gh0 w0 w1 w2 w3 w4 w5 : BitVec 128) :
    (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) ×
    (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) :=
  let s0 := simdRev64 w0; let s1 := simdRev64 w1; let s2 := simdRev64 w2
  let s3 := simdRev64 w3; let s4 := simdRev64 w4; let s5 := simdRev64 w5
  let (ab1, cd1, ef1, gh1) := sha512DoubleRound ab0 cd0 ef0 gh0 (simdAdd2D s0 (sha512KPair 0))
  let (ab2, cd2, ef2, gh2) := sha512DoubleRound ab1 cd1 ef1 gh1 (simdAdd2D s1 (sha512KPair 1))
  let (ab3, cd3, ef3, gh3) := sha512DoubleRound ab2 cd2 ef2 gh2 (simdAdd2D s2 (sha512KPair 2))
  let (ab4, cd4, ef4, gh4) := sha512DoubleRound ab3 cd3 ef3 gh3 (simdAdd2D s3 (sha512KPair 3))
  ((ab4, cd4, ef4, gh4), (s0, s1, s2, s3, s4, s5))

def initHalf2Spec (ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5 w6 w7 : BitVec 128) :
    (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) × Vector (BitVec 128) 8 :=
  let s6 := simdRev64 w6; let s7 := simdRev64 w7
  let (ab5, cd5, ef5, gh5) := sha512DoubleRound ab4 cd4 ef4 gh4 (simdAdd2D s4 (sha512KPair 4))
  let (ab6, cd6, ef6, gh6) := sha512DoubleRound ab5 cd5 ef5 gh5 (simdAdd2D s5 (sha512KPair 5))
  let (ab7, cd7, ef7, gh7) := sha512DoubleRound ab6 cd6 ef6 gh6 (simdAdd2D s6 (sha512KPair 6))
  let (ab8, cd8, ef8, gh8) := sha512DoubleRound ab7 cd7 ef7 gh7 (simdAdd2D s7 (sha512KPair 7))
  ((ab8, cd8, ef8, gh8), #v[s0, s1, s2, s3, s4, s5, s6, s7])

attribute [local irreducible]
  simdAdd2D simdExt8 simdRev64 sha512KPair
  Arm64.evalCryptoSha512Reg2 Arm64.evalCryptoSha512Reg3 in
theorem aarch64_sha3_init_half1 (bPtr : BitVec 64) (dqBlk : Dfrac)
    (ab0 cd0 ef0 gh0 w0 w1 w2 w3 w4 w5 : BitVec 128)
    {ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5 : BitVec 128}
    (h1 : initHalf1Spec ab0 cd0 ef0 gh0 w0 w1 w2 w3 w4 w5 =
      ((ab4, cd4, ef4, gh4), (s0, s1, s2, s3, s4, s5)))
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ (v8m v9m v27m v30m : BitVec 128),
      let wk4 := simdAdd2D s4 (sha512KPair 4)
      let intermed4 := sha512H (simdAdd2D (simdExt8 wk4 wk4) gh4) (simdExt8 ef4 gh4) (simdExt8 cd4 ef4)
      sha512Reaches onExit pl 0x12c#64
        (regsOwn { rb with
           x1 := bPtr, x10 := 0xfffffffffffffffc#64, x11 := rb.x9,
           simd := setKPairConsts { rb.simd with
             v0 := ab0, v1 := cd0, v2 := ef0, v3 := gh0, v8 := v8m, v9 := v9m,
             v20 := s0, v21 := s1, v22 := s2, v23 := s3, v24 := s4, v25 := s5,
             v26 := ef4, v27 := v27m, v28 := ab4, v29 := intermed4, v30 := v30m, v31 := cd4 } } ∗
         ptsTo bPtr dqBlk (Arm64.leBytes128 w0 ++ Arm64.leBytes128 w1) ∗
         ptsTo (bPtr + 32#64) dqBlk (Arm64.leBytes128 w2 ++ Arm64.leBytes128 w3) ∗
         ptsTo (bPtr + 64#64) dqBlk (Arm64.leBytes128 w4 ++ Arm64.leBytes128 w5) ∗ R) post) :
    sha512Reaches onExit pl 0x64#64
      (regsOwn { rb with
         x1 := bPtr,
         simd := setKPairConsts { rb.simd with v0 := ab0, v1 := cd0, v2 := ef0, v3 := gh0 } } ∗
       ptsTo bPtr dqBlk (Arm64.leBytes128 w0 ++ Arm64.leBytes128 w1) ∗
       ptsTo (bPtr + 32#64) dqBlk (Arm64.leBytes128 w2 ++ Arm64.leBytes128 w3) ∗
       ptsTo (bPtr + 64#64) dqBlk (Arm64.leBytes128 w4 ++ Arm64.leBytes128 w5) ∗ R) post := by
  dsimp only [sha512Reaches, sha512Atom, setKPairConsts]
  sym_chunk_steps (chunk := 10) to 0x12c
  dsimp (config := { zetaDelta := true }) only []
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', legacyRange8_size, bind_pure,
    forIn_range8_rev64_eq_rev64, rev64_pair_truncate_eq_simdRev64,
    zipSimdLanes_add64_eq_simdAdd2D, truncate128_append_shr64_eq_simdExt8, BitVec.or_self,
    simdAdd2D_sha512H_left, simdAdd2D_simdExt8_right]
  sym_bind_regs rbCur
  have hk := hcont rbCur.simd.v8 rbCur.simd.v9 rbCur.simd.v27 rbCur.simd.v30
  unfold initHalf1Spec at h1; dsimp only [sha512DoubleRound] at h1
  simp only [Prod.mk.injEq] at h1
  rcases h1 with ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  dsimp (config := { zetaDelta := true }) only [sha512Reaches, sha512Atom, setKPairConsts] at hk ⊢
  exact Reaches.mono_pre (by sep_perm) hk

attribute [local irreducible]
  simdAdd2D simdExt8 simdRev64 sha512KPair
  Arm64.evalCryptoSha512Reg2 Arm64.evalCryptoSha512Reg3 in
theorem aarch64_sha3_init_half2 (bPtr : BitVec 64) (dqBlk : Dfrac)
    (ab0 cd0 ef0 gh0 ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5 w6 w7 : BitVec 128)
    (v8m v9m v27m v30m : BitVec 128)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ (v8' v9' v10' v11' : BitVec 128),
      let out2 := initHalf2Spec ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5 w6 w7
      sha512Reaches onExit pl 0x1ac#64
        (regsOwn { rb with
           x1 := bPtr + 128#64,
           simd := setSha512WorkSimd
             (setKPairConsts { rb.simd with
               v0 := ab0, v1 := cd0, v2 := ef0, v3 := gh0,
               v8 := v8', v9 := v9', v10 := v10', v11 := v11' })
             out2.1.1 out2.1.2.1 out2.1.2.2.1 out2.1.2.2.2 out2.2 } ∗
         ptsTo (bPtr + 96#64) dqBlk (Arm64.leBytes128 w6 ++ Arm64.leBytes128 w7) ∗ R) post) :
    let wk4 := simdAdd2D s4 (sha512KPair 4)
    let intermed4 := sha512H (simdAdd2D (simdExt8 wk4 wk4) gh4) (simdExt8 ef4 gh4) (simdExt8 cd4 ef4)
    sha512Reaches onExit pl 0x12c#64
      (regsOwn { rb with
         x1 := bPtr,
         simd := setKPairConsts { rb.simd with
           v0 := ab0, v1 := cd0, v2 := ef0, v3 := gh0, v8 := v8m, v9 := v9m,
           v20 := s0, v21 := s1, v22 := s2, v23 := s3, v24 := s4, v25 := s5,
           v26 := ef4, v27 := v27m, v28 := ab4, v29 := intermed4, v30 := v30m, v31 := cd4 } } ∗
       ptsTo (bPtr + 96#64) dqBlk (Arm64.leBytes128 w6 ++ Arm64.leBytes128 w7) ∗ R) post := by
  dsimp only [sha512Reaches, sha512Atom, setKPairConsts]
  sym_chunk_steps (chunk := 10) to 0x1ac
  dsimp (config := { zetaDelta := true }) only []
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', legacyRange8_size, bind_pure,
    forIn_range8_rev64_eq_rev64, rev64_pair_truncate_eq_simdRev64,
    zipSimdLanes_add64_eq_simdAdd2D, truncate128_append_shr64_eq_simdExt8, BitVec.or_self,
    simdAdd2D_sha512H_left, simdAdd2D_simdExt8_right]
  sym_bind_regs rbCur
  have hk := hcont rbCur.simd.v8 rbCur.simd.v9 rbCur.simd.v10 rbCur.simd.v11
  dsimp (config := { zetaDelta := true }) only [sha512Reaches, sha512Atom, initHalf2Spec,
    sha512DoubleRound, setSha512WorkSimd, setKPairConsts] at hk ⊢
  simp only [Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ] at hk
  exact Reaches.mono_pre (by sep_perm) hk

end Loop

attribute [local irreducible] armv8Sha512InnerIter sha512DoubleRound simdAdd2D simdRev64 sha512KPair in
theorem block128_glue (ab0 cd0 ef0 gh0 : BitVec 128) (blk : List (BitVec 8))
    {ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5 : BitVec 128}
    (h1 : initHalf1Spec ab0 cd0 ef0 gh0
      (bytesToU128LE ((blk.drop (16 * 0)).take 16)) (bytesToU128LE ((blk.drop (16 * 1)).take 16))
      (bytesToU128LE ((blk.drop (16 * 2)).take 16)) (bytesToU128LE ((blk.drop (16 * 3)).take 16))
      (bytesToU128LE ((blk.drop (16 * 4)).take 16)) (bytesToU128LE ((blk.drop (16 * 5)).take 16)) =
      ((ab4, cd4, ef4, gh4), (s0, s1, s2, s3, s4, s5))) :
    let out2 := initHalf2Spec ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5
      (bytesToU128LE ((blk.drop (16 * 6)).take 16)) (bytesToU128LE ((blk.drop (16 * 7)).take 16))
    let st1 := armv8Sha512InnerIter 0 ((out2.1.1, out2.1.2.1, out2.1.2.2.1, out2.1.2.2.2), out2.2)
    let st2 := armv8Sha512InnerIter 1 st1
    let st3 := armv8Sha512InnerIter 2 st2
    let st4 := armv8Sha512InnerIter 3 st3
    (simdAdd2D st4.1.1 ab0, simdAdd2D st4.1.2.1 cd0,
     simdAdd2D st4.1.2.2.1 ef0, simdAdd2D st4.1.2.2.2 gh0) =
      armv8Sha512Block128 ab0 cd0 ef0 gh0 blk := by
  let w (i : Nat) := bytesToU128LE ((blk.drop (16 * i)).take 16)
  have hsvec : (Vector.ofFn fun i : Fin 8 => simdRev64 (w i.val)) =
      #v[simdRev64 (w 0), simdRev64 (w 1), simdRev64 (w 2), simdRev64 (w 3),
         simdRev64 (w 4), simdRev64 (w 5), simdRev64 (w 6), simdRev64 (w 7)] := by
    apply Vector.ext; intro j hj
    match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  unfold initHalf1Spec at h1; dsimp (config := { zetaDelta := true }) only [] at h1
  rcases hr1 : sha512DoubleRound ab0 cd0 ef0 gh0 _ with ⟨ab1, cd1, ef1, gh1⟩; rw [hr1] at h1
  rcases hr2 : sha512DoubleRound ab1 cd1 ef1 gh1 _ with ⟨ab2, cd2, ef2, gh2⟩; rw [hr2] at h1
  rcases hr3 : sha512DoubleRound ab2 cd2 ef2 gh2 _ with ⟨ab3, cd3, ef3, gh3⟩; rw [hr3] at h1
  rcases hr4 : sha512DoubleRound ab3 cd3 ef3 gh3 _ with ⟨ab4', cd4', ef4', gh4'⟩; rw [hr4] at h1
  simp only [Prod.mk.injEq] at h1
  rcases h1 with ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  unfold armv8Sha512Block128 initHalf2Spec
  dsimp only [w] at hsvec; rw [hsvec]
  simp only [Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, hr1, hr2, hr3, hr4]

end LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwLoop
