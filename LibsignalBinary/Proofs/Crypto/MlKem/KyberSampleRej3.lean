/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2

/-!
# Kyber-1024 `rej_sample` `n`-Chunk Inner Loops & Clamping Algebra (`KyberSampleRej3`)

Transfers `rejInner_chunks_ok` (`subAtom 1000`) from `SampleNttLoopRejKp.step_rej_chunks_kp`
and wraps `rejInnerDec2_chunks_ok` (`subAtom 1001`) from `KyberSampleRej2.step_rej_chunks_dec2`,
defines outer/clamping sub-atoms (`subAtom 1002..1009`), and provides slot bundles and `csel`
counter-clamping equivalences (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac MachineRegs Reaches regsOwn ptsTo ptsTo_append)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open CryptoGames.MLKEM (parseRej12Candidates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_replicate_zero
  rejChunksFoldPure clampSampled RejSlotRawInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom subAtom shiftPl
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine (
  shiftPlFor shiftPlFor_self codeAtomLoaded_retag
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (
  rejInnerSegAtom rejInnerDec2SegAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejKp (
  rejKpSubAtom rejKpRegs step_rej_chunks_kp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej2 (step_rej_chunks_dec2)

/-! ## 1. Outer `rej_sample` Wrapper & Clamping Sub-Atoms (`subAtom 1002..1009`) -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

@[expose] def rejWrapEnc1Atom : CodeAtom :=
  subAtom 1002 (slice_atom_bytes% kyberEncapsNeonAtom 0x25d0 0x334)
theorem rejWrapEnc1Atom_len : rejWrapEnc1Atom.bytes.length = 0x334 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejWrapEnc1Atom_eq :
    rejWrapEnc1Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x25d0).take 0x334 :=
  fast_slice_eq rfl rfl

@[expose] def rejWrapEnc2Atom : CodeAtom :=
  subAtom 1003 (slice_atom_bytes% kyberEncapsNeonAtom 0x3370 0x334)
theorem rejWrapEnc2Atom_len : rejWrapEnc2Atom.bytes.length = 0x334 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejWrapEnc2Atom_eq :
    rejWrapEnc2Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x3370).take 0x334 :=
  fast_slice_eq rfl rfl

@[expose] def rejWrapDec1Atom : CodeAtom :=
  subAtom 1004 (slice_atom_bytes% kyberDecapsNeonAtom 0x5f40 0x334)
theorem rejWrapDec1Atom_len : rejWrapDec1Atom.bytes.length = 0x334 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejWrapDec1Atom_eq :
    rejWrapDec1Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x5f40).take 0x334 :=
  fast_slice_eq rfl rfl

@[expose] def rejWrapDec2Atom : CodeAtom :=
  subAtom 1005 (slice_atom_bytes% kyberDecapsNeonAtom 0x6ce0 0x334)
theorem rejWrapDec2Atom_len : rejWrapDec2Atom.bytes.length = 0x334 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejWrapDec2Atom_eq :
    rejWrapDec2Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x6ce0).take 0x334 :=
  fast_slice_eq rfl rfl

@[expose] def rejClampEnc1Atom : CodeAtom :=
  subAtom 1006 (slice_atom_bytes% kyberEncapsNeonAtom 0x2904 0xb8)
theorem rejClampEnc1Atom_len : rejClampEnc1Atom.bytes.length = 0xb8 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejClampEnc1Atom_norel : rejClampEnc1Atom.relocs = [] := rfl
theorem rejClampEnc1Atom_align : Nat.max rejClampEnc1Atom.align 4 % 4 = 0 := rfl
theorem rejClampEnc1Atom_eq :
    rejClampEnc1Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x2904).take 0xb8 :=
  fast_slice_eq rfl rfl

@[expose] def rejClampEnc2Atom : CodeAtom :=
  subAtom 1007 (slice_atom_bytes% kyberEncapsNeonAtom 0x36a4 0xdc)
theorem rejClampEnc2Atom_len : rejClampEnc2Atom.bytes.length = 0xdc := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejClampEnc2Atom_norel : rejClampEnc2Atom.relocs = [] := rfl
theorem rejClampEnc2Atom_align : Nat.max rejClampEnc2Atom.align 4 % 4 = 0 := rfl
theorem rejClampEnc2Atom_eq :
    rejClampEnc2Atom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x36a4).take 0xdc :=
  fast_slice_eq rfl rfl

@[expose] def rejClampDec1Atom : CodeAtom :=
  subAtom 1008 (slice_atom_bytes% kyberDecapsNeonAtom 0x6274 0xb8)
theorem rejClampDec1Atom_len : rejClampDec1Atom.bytes.length = 0xb8 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejClampDec1Atom_norel : rejClampDec1Atom.relocs = [] := rfl
theorem rejClampDec1Atom_align : Nat.max rejClampDec1Atom.align 4 % 4 = 0 := rfl
theorem rejClampDec1Atom_eq :
    rejClampDec1Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x6274).take 0xb8 :=
  fast_slice_eq rfl rfl

@[expose] def rejClampDec2Atom : CodeAtom :=
  subAtom 1009 (slice_atom_bytes% kyberDecapsNeonAtom 0x7014 0xdc)
theorem rejClampDec2Atom_len : rejClampDec2Atom.bytes.length = 0xdc := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
theorem rejClampDec2Atom_norel : rejClampDec2Atom.relocs = [] := rfl
theorem rejClampDec2Atom_align : Nat.max rejClampDec2Atom.align 4 % 4 = 0 := rfl
theorem rejClampDec2Atom_eq :
    rejClampDec2Atom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x7014).take 0xdc :=
  fast_slice_eq rfl rfl

theorem reaches_subslice_code {onExit : ProcessOutcome → Prop}
    {parentAtom sub : CodeAtom} {pl : LinkPlacement} {start : Nat}
    (hsub : CodeAtomLoaded parentAtom pl ⊢
      CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    {pc : BitVec 64} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc
      (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        (Rest ∗ CodeAtomLoaded parentAtom pl)) post) :
    Reaches onExit pc (CodeAtomLoaded parentAtom pl ∗ Rest) post := by
  refine AtomSep.Reaches.mono_pre ?_ hstep
  rw [AtomSep.pers_dup (CodeAtomLoaded parentAtom pl)]
  exact (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ hsub)).trans (by sep_perm)

/-! ## 2. Slot Bundles & Clamping Arithmetic -/

theorem rejSlotRawInv_sampled_le_271 {cands : List Nat} {sampled : Nat} {hws : List (BitVec 16)}
    (h : RejSlotRawInv cands sampled hws) : sampled ≤ 271 := by
  rcases h.2.1 with ⟨hlt, _⟩ | ⟨_, hle, _⟩ <;> omega

theorem bv64_uge256 {s : Nat} (hs : s ≤ 271) (h : 0x100#64 ≤ BitVec.ofNat 64 s) : 256 ≤ s := by
  rw [BitVec.le_def] at h; change 256 ≤ (BitVec.ofNat 64 s).toNat at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h

theorem bv64_ult256 {s : Nat} (hs : s ≤ 271) (h : ¬ (0x100#64 ≤ BitVec.ofNat 64 s)) : s < 256 := by
  rw [BitVec.le_def] at h; change ¬ (256 ≤ (BitVec.ofNat 64 s).toNat) at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega

theorem bv64_csel_clamp {s : Nat} (hs : s ≤ 271) :
    (if 0xff#64 < BitVec.ofNat 64 s then 256#64 else BitVec.ofNat 64 s) =
      BitVec.ofNat 64 (clampSampled s) := by
  unfold clampSampled
  have hiff : (0xff#64 < BitVec.ofNat 64 s) ↔ (255 < s) := by
    rw [BitVec.lt_def]; change 255 < (BitVec.ofNat 64 s).toNat ↔ 255 < s
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s
  · have hc : 0xff#64 < BitVec.ofNat 64 s := hiff.mpr h
    simp only [hc, h, ↓reduceIte]
  · have hnc : ¬ (0xff#64 < BitVec.ofNat 64 s) := fun hc => h (hiff.mp hc)
    simp only [hnc, h, ↓reduceIte]

theorem bv64_csel_clamp_decide {s : Nat} (hs : s ≤ 271) :
    (if decide (0xff#64 < BitVec.ofNat 64 s) = true then 256#64 else BitVec.ofNat 64 s) =
      BitVec.ofNat 64 (clampSampled s) := by
  simp only [decide_eq_true_eq]; exact bv64_csel_clamp hs

theorem bv64_lt256_iff_clamp {s : Nat} (hs : s ≤ 271) :
    (BitVec.ofNat 64 s < 0x100#64) ↔ clampSampled s < 256 := by
  unfold clampSampled
  rw [BitVec.lt_def]; change (BitVec.ofNat 64 s).toNat < 256 ↔ (if 255 < s then 256 else s) < 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_not_lt256_iff_clamp {s : Nat} (hs : s ≤ 271) :
    ¬ (BitVec.ofNat 64 s < 0x100#64) ↔ clampSampled s = 256 := by
  rw [bv64_lt256_iff_clamp hs]; unfold clampSampled
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_hi255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    (0xff#64 < BitVec.ofNat 64 s) ↔ clampSampled s = 256 := by
  unfold clampSampled
  rw [BitVec.lt_def]; change 255 < (BitVec.ofNat 64 s).toNat ↔ (if 255 < s then 256 else s) = 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_not_hi255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    ¬ (0xff#64 < BitVec.ofNat 64 s) ↔ clampSampled s < 256 := by
  rw [bv64_hi255_iff_clamp hs]; unfold clampSampled
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_le255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    (BitVec.ofNat 64 s ≤ 0xff#64) ↔ clampSampled s < 256 := by
  unfold clampSampled
  rw [BitVec.le_def]; change (BitVec.ofNat 64 s).toNat ≤ 255 ↔ (if 255 < s then 256 else s) < 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : 255 < s <;> (simp [h]; try omega)

theorem bv64_not_le255_iff_clamp {s : Nat} (hs : s ≤ 271) :
    ¬ (BitVec.ofNat 64 s ≤ 0xff#64) ↔ clampSampled s = 256 := by
  rw [bv64_le255_iff_clamp hs]; unfold clampSampled
  by_cases h : 255 < s <;> (simp [h]; try omega)

@[expose] def cnts4 (cntPtr : BitVec 64) (s0 s1 s2 s3 : Nat) : SepProp :=
  ptsTo cntPtr .full (leBytes64 (BitVec.ofNat 64 s0)) ∗
  ptsTo (cntPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 s1)) ∗
  ptsTo (cntPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
  ptsTo (cntPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 s3))

@[expose] def slots4 (slotBase : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) : SepProp :=
  ptsTo slotBase .full (packHalfwordsLE h0) ∗
  ptsTo (slotBase + 544#64) .full (packHalfwordsLE h1) ∗
  ptsTo (slotBase + 1088#64) .full (packHalfwordsLE h2) ∗
  ptsTo (slotBase + 1632#64) .full (packHalfwordsLE h3)

@[expose] def sqz4 (sqzBase : BitVec 64) (stride : Nat) (dq : Dfrac)
    (b0 b1 b2 b3 : List (BitVec 8)) : SepProp :=
  ptsTo sqzBase dq b0 ∗
  ptsTo (sqzBase + BitVec.ofNat 64 stride) dq b1 ∗
  ptsTo (sqzBase + BitVec.ofNat 64 (2 * stride)) dq b2 ∗
  ptsTo (sqzBase + BitVec.ofNat 64 (3 * stride)) dq b3

theorem cnts4_zero_of_q0 {cntPtr : BitVec 64} (hbnd : cntPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo (cntPtr + 16#64) .full (leBytes128 0#128) ∗
     ptsTo cntPtr .full (leBytes128 0#128)) = cnts4 cntPtr 0 0 0 0 := by
  have heq : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide +kernel
  have hl8 : (leBytes64 0#64).length = 8 := rfl
  have hb16 : (cntPtr + 16#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have had24 : (cntPtr + 16#64) + 8#64 = cntPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [heq, ptsTo_append (by rw [hl8]; omega), ptsTo_append (by rw [hl8]; omega), hl8, had24]
  unfold cnts4; sep_perm

theorem slots4_zero_of_zeros2176 {slotBase : BitVec 64} (hbnd : slotBase.toNat + 2176 ≤ 2 ^ 64) :
    ptsTo slotBase .full (List.replicate 2176 0#8) =
      slots4 slotBase (List.replicate 272 0#16) (List.replicate 272 0#16)
        (List.replicate 272 0#16) (List.replicate 272 0#16) := by
  have hz544 : packHalfwordsLE (List.replicate 272 0#16) = List.replicate 544 0#8 :=
    packHalfwordsLE_replicate_zero 272
  have hrep : List.replicate 2176 0#8 =
      List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++
        (List.replicate 544 0#8 ++ List.replicate 544 0#8)) := by
    simp only [← List.replicate_add]
  have hl : (List.replicate 544 0#8).length = 544 := List.length_replicate
  have hb1 : (slotBase + 544#64).toNat + 1632 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hb2 : ((slotBase + 544#64) + 544#64).toNat + 1088 ≤ 2 ^ 64 := by
    rw [BitVec.add_assoc, show (544#64 : BitVec 64) + 544#64 = 1088#64 from rfl,
        BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hrep, ptsTo_append (by rw [List.length_append, List.length_append, hl]; omega), hl,
      ptsTo_append (by rw [List.length_append, hl]; omega), hl,
      ptsTo_append (by rw [hl]; omega), hl, ← hz544]
  have ha2 : (slotBase + 544#64) + 544#64 = slotBase + 1088#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : (slotBase + 1088#64) + 544#64 = slotBase + 1632#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha2, ha3]; unfold slots4; sep_perm

/-! ## 3. `n`-Chunk Inner Loop Steppers (`subAtom 1000` & `subAtom 1001`) -/

theorem simd_eta (v : AtomSep.SimdRegs) :
    ({ v0 := v.v0, v1 := v.v1, v2 := v.v2, v3 := v.v3, v4 := v.v4, v5 := v.v5, v6 := v.v6, v7 := v.v7,
       v8 := v.v8, v9 := v.v9, v10 := v.v10, v11 := v.v11, v12 := v.v12, v13 := v.v13, v14 := v.v14, v15 := v.v15,
       v16 := v.v16, v17 := v.v17, v18 := v.v18, v19 := v.v19, v20 := v.v20, v21 := v.v21, v22 := v.v22, v23 := v.v23,
       v24 := v.v24, v25 := v.v25, v26 := v.v26, v27 := v.v27, v28 := v.v28, v29 := v.v29, v30 := v.v30, v31 := v.v31 } : AtomSep.SimdRegs) = v := by
  cases v; rfl

@[expose] def RejFoldKeep (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x12 = rb.x12 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.fpsr = rb.fpsr ∧ rb'.simd = rb.simd

private theorem rejFoldKeep_of_kpRegs {rb : MachineRegs} {slotPtr : BitVec 64}
    (hx12 : rb.x12 = slotPtr) (x11 x13 x14 x15 x16 x0 x17 x18 : BitVec 64) (pst : Arm64.PState) :
    RejFoldKeep rb (rejKpRegs rb x11 slotPtr x13 x14 x15 x16 x0 x17 x18 pst) := by
  unfold RejFoldKeep rejKpRegs
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx12.symm,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rejInner_bytes_eq_kp : rejKpSubAtom.bytes = rejInnerSegAtom.bytes := by
  decide +kernel

theorem rejInner_chunks_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    {cands : List Nat} {sampled n : Nat} {hws : List (BitVec 16)}
    (hn1 : 1 ≤ n) (hn21 : n ≤ 21) (hbuf : 24 * n ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (_hslot : slotPtr.toNat + 544 ≤ 2 ^ 64)
    (hinv : RejSlotRawInv cands sampled hws)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 sampled) (hx12 : rb.x12 = slotPtr)
    (hx13 : rb.x13 = bufPtr + 11#64) (hx14 : rb.x14 = BitVec.ofNat 64 n)
    (hcont : ∀ rb' : MachineRegs, RejFoldKeep rb rb' →
      let res := rejChunksFoldPure buf n sampled hws
      RejSlotRawInv (cands ++ parseRej12Candidates (buf.take (24 * n))) res.1 res.2 →
      rb'.x11 = BitVec.ofNat 64 res.1 →
      Reaches onExit (pl.atomAddr rejInnerSegAtom.id - 44#64)
        (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerSegAtom.id + 0x10#64)
      (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrb_eq : rb = rejKpRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
      (BitVec.ofNat 64 (m + 1)) rb.x15 rb.x16 rb.x0 rb.x17 rb.x18 rb.pstate := by
    cases rb; dsimp only at *; subst hx11 hx12 hx13 hx14; rfl
  let plSub := shiftPlFor pl rejKpSubAtom.id (pl.atomAddr rejInnerSegAtom.id)
  have haddr : plSub.atomAddr rejKpSubAtom.id = pl.atomAddr rejInnerSegAtom.id :=
    shiftPlFor_self pl rejKpSubAtom.id _
  have hretag : CodeAtomLoaded rejInnerSegAtom pl ⊢ CodeAtomLoaded rejKpSubAtom plSub :=
    codeAtomLoaded_retag rejInner_bytes_eq_kp rfl rfl rfl rfl haddr
  have hpre :
      (CodeAtomLoaded rejInnerSegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) ⊢
      (CodeAtomLoaded rejKpSubAtom plSub ∗
        regsOwn (rejKpRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
          (BitVec.ofNat 64 (m + 1)) rb.x15 rb.x16 rb.x0 rb.x17 rb.x18 rb.pstate) ∗
        ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE hws) ∗
        (CodeAtomLoaded rejInnerSegAtom pl ∗ R)) := by
    rw [← hrb_eq, AtomSep.pers_dup_left (CodeAtomLoaded rejInnerSegAtom pl)]
    exact (AtomSep.sepConj_mono_left _ hretag).trans (by sep_perm)
  rw [← haddr]
  refine Reaches.mono_pre hpre ?_
  refine step_rej_chunks_kp (pl := plSub) rb m (rejSlotRawInv_sampled_le_271 hinv)
    (by omega) hinv.1 hbuf hbuf64 (fun wbase' acc' x0' x17' x18' pst' => ?_)
  rw [haddr]
  refine Reaches.mono_pre ?_
    (hcont _ (rejFoldKeep_of_kpRegs hx12
      (BitVec.ofNat 64 (rejChunksFoldPure buf (m + 1) sampled hws).1)
      ((bufPtr + BitVec.ofNat 64 (24 * (m + 1))) + 11#64) 0#64 wbase' acc' x0' x17' x18' pst')
      (hinv.step_chunks buf (m + 1) hbuf) rfl)
  exact (AtomSep.sepConj_elim_right _ _).trans (by sep_perm)

theorem rejInnerDec2_chunks_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {bufPtr slotPtr : BitVec 64} {dq : Dfrac} {buf : List (BitVec 8)}
    {cands : List Nat} {sampled n : Nat} {hws : List (BitVec 16)}
    (hn1 : 1 ≤ n) (hn21 : n ≤ 21) (hbuf : 24 * n ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (_hslot : slotPtr.toNat + 544 ≤ 2 ^ 64)
    (hinv : RejSlotRawInv cands sampled hws)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx11 : rb.x11 = BitVec.ofNat 64 sampled) (hx12 : rb.x12 = slotPtr)
    (hx13 : rb.x13 = bufPtr + 11#64) (hx14 : rb.x14 = BitVec.ofNat 64 n)
    (hcont : ∀ rb' : MachineRegs, RejFoldKeep rb rb' →
      let res := rejChunksFoldPure buf n sampled hws
      RejSlotRawInv (cands ++ parseRej12Candidates (buf.take (24 * n))) res.1 res.2 →
      rb'.x11 = BitVec.ofNat 64 res.1 →
      Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id - 44#64)
        (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb' ∗ ptsTo bufPtr dq buf ∗
          ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejInnerDec2SegAtom.id + 0x10#64)
      (CodeAtomLoaded rejInnerDec2SegAtom pl ∗ regsOwn rb ∗ ptsTo bufPtr dq buf ∗
        ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrb_eq : rb = rejKpRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
      (BitVec.ofNat 64 (m + 1)) rb.x15 rb.x16 rb.x0 rb.x17 rb.x18 rb.pstate := by
    cases rb; dsimp only at *; subst hx11 hx12 hx13 hx14; rfl
  rw [hrb_eq]
  refine step_rej_chunks_dec2 (pl := pl) rb m (rejSlotRawInv_sampled_le_271 hinv)
    (by omega) hinv.1 hbuf hbuf64 (fun wbase' acc' x0' x17' x18' pst' => ?_)
  exact hcont _ (rejFoldKeep_of_kpRegs hx12
    (BitVec.ofNat 64 (rejChunksFoldPure buf (m + 1) sampled hws).1)
    ((bufPtr + BitVec.ofNat 64 (24 * (m + 1))) + 11#64) 0#64 wbase' acc' x0' x17' x18' pst')
    (hinv.step_chunks buf (m + 1) hbuf) rfl

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
