/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatPost
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatSub
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul

/-!
# Track C: `tHat = A ◦ sHat + eHat` Proof (`FromSeedThat`)

Proves `step_trackC : TrackCContract` (`+0x65d0 .. +0x6a6c` of `generateKeypairAtom`) for
`KeyPairCompressedBytes::from_seed` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThat

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs Reaches regsOwn ptsTo ptsTo_append ptsToUninit sepConj_elim_right
  bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom zetaAtom FromSeedLoadedCtx ctx_genKp ctx_zeta dup_ctx_roData
  polyBounded16_mono
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len poly32Bytes
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  reaches_with_scratch512 reaches_restore_scratch512
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  polyQ0Bytes polyQ1Bytes polyQ2Bytes polyQ3Bytes ptsTo_poly32Bytes_quarters
  zetaQuartersSep reaches_enter_named_subAtom_zetaQ reaches_exit_named_subAtom_zetaQ
  zeroPoly16 replicate512_eq_poly32Bytes_zeroPoly16
  neonDot3Poly16 dot3_accum_from_zero neonToStdAddBarrett16 neonThatRow_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  aMat9Sep polyVec3Sep TrackCContract
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 (
  readReg64_gpr9 readReg64_gpr1 bv64_add_eq with_goal_regs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul (ThatConsts)

private theorem readReg64_gpr0 (r : MachineRegs) : r.readReg64 (.gpr 0#5) = r.x0 := rfl
attribute [local simp] readReg64_gpr0 readReg64_gpr1 readReg64_gpr9 bv64_add_eq
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatPost (
  postDotSubAtom step_post_dot_all
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatSub (
  thatBodySubAtom thatBodySubAtom_len step_col_iter
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd vecDotNtt neonPolyNttMul16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)

private theorem ptsTo_pairs8_that (addr : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) :
    ptsTo addr dq
      (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
       ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    (ptsTo addr dq (leBytes128 v0 ++ leBytes128 v1) ∗
     ptsTo (addr + 0x20#64) dq (leBytes128 v2 ++ leBytes128 v3) ∗
     ptsTo (addr + 0x40#64) dq (leBytes128 v4 ++ leBytes128 v5) ∗
     ptsTo (addr + 0x60#64) dq (leBytes128 v6 ++ leBytes128 v7)) := by
  have hp : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 0x20 := by intro a b; simp
  have hh : ∀ a b c d : BitVec 128,
      ((leBytes128 a ++ leBytes128 b) ++ (leBytes128 c ++ leBytes128 d)).length = 0x40 := by
    intro a b c d; simp
  rw [ptsTo_append (bs1 := (leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) (by simp), hh,
      ptsTo_append (bs1 := leBytes128 v0 ++ leBytes128 v1) (by simp), hp,
      ptsTo_append (bs1 := leBytes128 v4 ++ leBytes128 v5) (by simp), hp]
  have ha : (addr + 0x40#64) + 0x20#64 = addr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha]; sep_perm

private theorem step_zero_acc {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr ePtr : BitVec 64}
    {x1v x8v x9v : BitVec 64} {accInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = ePtr + 0x10#64)
    (hacc_ptr : sp + 0x08d0#64 + (x1v <<< 9) = accPtr)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v + 1#64 → rb'.x2 = 0#64 → rb'.x3 = accPtr → rb'.x4 = x9v →
      rb'.x8 = x8v → rb'.x9 = x9v + 0x600#64 → rb'.x10 = ePtr + 0x10#64 →
      Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x054#64)
        (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0#64)
      (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb ∗
       ptsTo accPtr .full (poly32Bytes accInit) ∗ R) post := by
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx8 hx9 hx10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx1.symm; cases hx8.symm; cases hx9.symm
  subst hfp hx0 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2
  rw [ptsTo_poly32Bytes_quarters accPtr .full accInit]
  dsimp only [polyQ0Bytes, polyQ1Bytes, polyQ2Bytes, polyQ3Bytes]
  rw [ptsTo_pairs8_that accPtr .full,
      ptsTo_pairs8_that (accPtr + 0x80#64) .full,
      ptsTo_pairs8_that (accPtr + 0x100#64) .full,
      ptsTo_pairs8_that (accPtr + 0x180#64) .full]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ntt768_chunk_steps (latch := false) to 0x014
  simp only [bv64_add_eq, hacc_ptr]
  ntt768_chunk_steps (latch := false) to 0x054
  refine with_goal_regs ?_; intro rb'
  have hgoal := hcont rb'
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp +zetaDelta) rfl rfl rfl rfl (by simp +zetaDelta) rfl
  rw [← replicate512_eq_poly32Bytes_zeroPoly16] at hgoal
  have hrep : List.replicate 512 (0#8) = poly32Bytes (fun _ => 0#128) :=
    FromSeedSubBase.poly32Bytes_zero.symm
  rw [hrep, ptsTo_poly32Bytes_quarters accPtr .full (fun _ => 0#128)] at hgoal
  dsimp only [polyQ0Bytes, polyQ1Bytes, polyQ2Bytes, polyQ3Bytes] at hgoal
  rw [ptsTo_pairs8_that accPtr .full,
      ptsTo_pairs8_that (accPtr + 0x80#64) .full,
      ptsTo_pairs8_that (accPtr + 0x100#64) .full,
      ptsTo_pairs8_that (accPtr + 0x180#64) .full] at hgoal
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hgoal ⊢
  exact Reaches.mono_pre (by sep_perm) hgoal

private theorem split_zero_1536 (base : BitVec 64) :
    ptsTo base .full (List.replicate 0x0600 0#8) =
      (ptsTo base .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗
       ptsTo (base + 0x0200#64) .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗
       ptsTo (base + 0x0400#64) .full (poly32Bytes (PolyVec128 zeroPoly16))) := by
  have hsplit : List.replicate 0x0600 (0#8) =
      List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++ List.replicate 512 0#8) := by decide
  rw [hsplit, ptsTo_append (by decide), List.length_replicate,
      ptsTo_append (by decide), List.length_replicate,
      replicate512_eq_poly32Bytes_zeroPoly16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem dup_trackC_ctx (pl : LinkPlacement) :
    AtomSep.Entails (FromSeedLoadedCtx pl)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ FromSeedLoadedCtx pl) := by
  refine (dup_ctx_roData (ctx_genKp pl)).trans ?_
  refine (AtomSep.sepConj_mono_left _ (dup_ctx_roData (ctx_zeta pl))).trans ?_
  sep_perm

private theorem dot_size_256 (a0 a1 a2 s0 s1 s2 : Poly16) :
    (neonDot3Poly16 a0 a1 a2 s0 s1 s2).size = 256 := by
  simp [neonDot3Poly16, polyAdd16]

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

private theorem thatBodyBytes_eq :
    FromSeedThatSub.thatBodyBytes = (generateKeypairAtom.bytes.drop 0x6620).take 0x44c :=
  fast_slice_eq rfl rfl

private theorem thatBodyRel_ok :
    generateKeypairAtom.relocs.all (fun r => decide (r.offset < 0x6620 ∨ 0x6620 + 0x44c ≤ r.offset)) = true := by
  decide +kernel

attribute [local irreducible]
  FromSeedLoadedCtx PolyVec128 poly32Bytes neonPolyNttMul16 polyAdd16
  neonDot3Poly16 neonToStdAddBarrett16 zeroPoly16

private theorem step_row_iter {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr a0Ptr a1Ptr a2Ptr ePtr : BitVec 64}
    {x1v x8v x9v : BitVec 64}
    {a0 a1 a2 s0 s1 s2 e : Poly16} {accInit sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = ePtr + 0x10#64)
    (hacc_ptr : sp + 0x08d0#64 + (x1v <<< 9) = accPtr)
    (hacc_x8 : sp + 0x08d0#64 + x8v = accPtr + 0x10#64)
    (ha0 : sp + 0x08d0#64 + x9v = a0Ptr)
    (ha1 : sp + 0x08d0#64 + (x9v + 0x200#64) = a1Ptr)
    (ha2 : sp + 0x08d0#64 + (x9v + 0x400#64) = a2Ptr)
    (hrow_case :
      (x9v = 0x600#64 ∨ x9v = 0xc00#64) ∧
        (∀ rb' : MachineRegs,
          ThatConsts sp zetaBase rb' →
          rb'.x1 = x1v + 1#64 → rb'.x8 = x8v + 0x200#64 →
          rb'.x9 = x9v + 0x600#64 → rb'.x10 = ePtr + 0x210#64 →
          Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0#64)
            (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
             zetaQuartersSep zetaBase ∗
             ptsTo accPtr .full
               (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 (neonDot3Poly16 a0 a1 a2 s0 s1 s2) e))) ∗
             ptsTo a0Ptr .full (poly32Bytes (PolyVec128 a0)) ∗
             ptsTo a1Ptr .full (poly32Bytes (PolyVec128 a1)) ∗
             ptsTo a2Ptr .full (poly32Bytes (PolyVec128 a2)) ∗
             polyVec3Sep (sp + 0x2110#64) .full (fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2) ∗
             ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 s2))) ∗
             ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post)
      ∨
      x9v = 0x1200#64 ∧
        (∀ rb' : MachineRegs,
          rb'.sp = sp → rb'.x29 = sp + 0x7550#64 →
          Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x44c#64)
            (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
             zetaQuartersSep zetaBase ∗
             ptsTo accPtr .full
               (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 (neonDot3Poly16 a0 a1 a2 s0 s1 s2) e))) ∗
             ptsTo a0Ptr .full (poly32Bytes (PolyVec128 a0)) ∗
             ptsTo a1Ptr .full (poly32Bytes (PolyVec128 a1)) ∗
             ptsTo a2Ptr .full (poly32Bytes (PolyVec128 a2)) ∗
             polyVec3Sep (sp + 0x2110#64) .full (fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2) ∗
             ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 s2))) ∗
             ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post)) :
    Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0#64)
      (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb ∗
       zetaQuartersSep zetaBase ∗
       ptsTo accPtr .full (poly32Bytes accInit) ∗
       ptsTo a0Ptr .full (poly32Bytes (PolyVec128 a0)) ∗
       ptsTo a1Ptr .full (poly32Bytes (PolyVec128 a1)) ∗
       ptsTo a2Ptr .full (poly32Bytes (PolyVec128 a2)) ∗
       polyVec3Sep (sp + 0x2110#64) .full (fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes sInit) ∗
       ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post := by
  have hs_ptr0 : sp + 0x08d0#64 + 0#64 = (sp + 0x2110#64) - 0x1840#64 := by
    simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have hs_ptr1 : sp + 0x08d0#64 + 0x200#64 = (sp + 0x2310#64) - 0x1840#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have hs_ptr2 : sp + 0x08d0#64 + 0x400#64 = (sp + 0x2510#64) - 0x1840#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have hs1_off : (sp + 0x2110#64) + 0x200#64 = sp + 0x2310#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs2_off : (sp + 0x2110#64) + 0x400#64 = sp + 0x2510#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold polyVec3Sep
  dsimp only
  rw [hs1_off, hs2_off]
  have hrow0 : Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0#64)
      (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb ∗ ptsTo accPtr .full (poly32Bytes accInit) ∗
       (zetaQuartersSep zetaBase ∗
        ptsTo a0Ptr .full (poly32Bytes (PolyVec128 a0)) ∗
        ptsTo a1Ptr .full (poly32Bytes (PolyVec128 a1)) ∗
        ptsTo a2Ptr .full (poly32Bytes (PolyVec128 a2)) ∗
        ptsTo (sp + 0x2110#64) .full (poly32Bytes (PolyVec128 s0)) ∗
        ptsTo (sp + 0x2310#64) .full (poly32Bytes (PolyVec128 s1)) ∗
        ptsTo (sp + 0x2510#64) .full (poly32Bytes (PolyVec128 s2)) ∗
        ptsTo (sp + 0x2730#64) .full (poly32Bytes sInit) ∗
        ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R)) post := by
    refine step_zero_acc hc hx1 hx8 hx9 hx10 hacc_ptr
      fun rbZ hcZ h1Z h2Z h3Z h4Z h8Z h9Z h10Z => ?_
    -- Column j = 0
    refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
      (step_col_iter (accPtr := accPtr) (aCur := a0Ptr) (bCur := sp + 0x2110#64)
        (a := a0) (b := s0) (acc := zeroPoly16) (sInit := sInit) hsp16
        hcZ h1Z h2Z h3Z h4Z h8Z h9Z h10Z ha0 hs_ptr0
        (Or.inl ⟨Or.inl rfl, fun rbJ1 hcJ1 h1_1 h2_1 h3_1 h4_1 h8_1 h9_1 h10_1 _ => ?_⟩))
    -- Column j = 1
    refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
      (step_col_iter (accPtr := accPtr) (aCur := a1Ptr) (bCur := sp + 0x2310#64)
        (a := a1) (b := s1)
        (acc := polyAdd16 (neonPolyNttMul16 a0 s0) zeroPoly16)
        (sInit := PolyVec128 (neonPolyNttMul16 a0 s0)) hsp16
        hcJ1 h1_1 h2_1 h3_1 h4_1 h8_1 h9_1 h10_1 ha1 hs_ptr1
        (Or.inl ⟨Or.inr rfl, fun rbJ2 hcJ2 h1_2 h2_2 h3_2 h4_2 h8_2 h9_2 h10_2 _ => ?_⟩))
    -- Column j = 2
    have hx4_2 : x9v + 0x200#64 + 0x200#64 = x9v + 0x400#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hx4_2] at h4_2
    refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
      (step_col_iter (accPtr := accPtr) (aCur := a2Ptr) (bCur := sp + 0x2510#64)
        (a := a2) (b := s2)
        (acc := polyAdd16 (neonPolyNttMul16 a1 s1) (polyAdd16 (neonPolyNttMul16 a0 s0) zeroPoly16))
        (sInit := PolyVec128 (neonPolyNttMul16 a1 s1)) hsp16
        hcJ2 h1_2 h2_2 h3_2 h4_2 h8_2 h9_2 h10_2 ha2 hs_ptr2
        (Or.inr ⟨rfl, fun rbPost hcP h1_P h3_P h8_P h9_P h10_P hv3_P => ?_⟩))
    rw [dot3_accum_from_zero a0 a1 a2 s0 s1 s2]
    let dot := neonDot3Poly16 a0 a1 a2 s0 s1 s2
    have hdot_sz : dot.size = 256 := dot_size_256 a0 a1 a2 s0 s1 s2
    -- Post-dot setup (`0x3ac .. 0x3b8`: 3 insns) + `postDotSubAtom` (`0x3b8 .. 0x43c`)
    have hpost_init : Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x3ac#64)
        (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rbPost ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 dot)) ∗
         ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗
         (zetaQuartersSep zetaBase ∗
          ptsTo a0Ptr .full (poly32Bytes (PolyVec128 a0)) ∗
          ptsTo a1Ptr .full (poly32Bytes (PolyVec128 a1)) ∗
          ptsTo a2Ptr .full (poly32Bytes (PolyVec128 a2)) ∗
          ptsTo (sp + 0x2110#64) .full (poly32Bytes (PolyVec128 s0)) ∗
          ptsTo (sp + 0x2310#64) .full (poly32Bytes (PolyVec128 s1)) ∗
          ptsTo (sp + 0x2510#64) .full (poly32Bytes (PolyVec128 s2)) ∗
          ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 s2))) ∗ R)) post := by
      rcases hcP with ⟨hspP, hfpP, hx0P, hx11P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P, hx18P,
        hv0P, hv1P, hv2P⟩
      cases rbPost; rename_i simdP; cases simdP
      dsimp only at hspP hfpP hx0P h1_P h3_P h8_P h9_P h10_P hx11P hx12P
      dsimp only at hx13P hx14P hx15P hx16P hx17P hx18P hv0P hv1P hv2P hv3_P ⊢
      cases hspP.symm; cases h3_P.symm; cases h8_P.symm
      subst hfpP hx0P h1_P h9_P h10_P hx11P hx12P
      subst hx13P hx14P hx15P hx16P hx17P hx18P hv0P hv1P hv2P hv3_P
      ntt768_chunk_steps (latch := false) to 0x3b8
      refine with_goal_regs ?_; intro rbPrePost
      refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
        (reaches_enter_named_subAtom (atom := thatBodySubAtom) (pl := pl') (rb := rbPrePost)
          postDotSubAtom rfl thatBodySubAtom_len
          (start := 0x3b8) (len := 0x084) (by decide +kernel) fun plPost hlinkPost => ?_)
      refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
        (step_post_dot_all (pl' := plPost) (sp := sp) (zetaBase := zetaBase)
          (accPtr := accPtr) (ePtr := ePtr) (x1v := x1v + 1#64) (x8v := x8v)
          (x9v := x9v + 0x600#64) (x10v := ePtr + 0x10#64) (rb := rbPrePost) (e := e) hdot_sz
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rfl (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) rfl rfl rfl rfl hacc_x8
          fun rbEnd hcE h1_E h8_E h9_E h10_E => ?_)
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded postDotSubAtom plPost ∗ regsOwn rbEnd ∗
          (CodeAtomLoaded thatBodySubAtom pl' ∗
           (ptsTo accPtr .full (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dot e))) ∗
            ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗
            (zetaQuartersSep zetaBase ∗
             ptsTo a0Ptr .full (poly32Bytes (PolyVec128 a0)) ∗
             ptsTo a1Ptr .full (poly32Bytes (PolyVec128 a1)) ∗
             ptsTo a2Ptr .full (poly32Bytes (PolyVec128 a2)) ∗
             ptsTo (sp + 0x2110#64) .full (poly32Bytes (PolyVec128 s0)) ∗
             ptsTo (sp + 0x2310#64) .full (poly32Bytes (PolyVec128 s1)) ∗
             ptsTo (sp + 0x2510#64) .full (poly32Bytes (PolyVec128 s2)) ∗
             ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 s2))) ∗ R))))
        (by sep_cancel) ?_
      refine reaches_exit_named_subAtom (atom := thatBodySubAtom) (pl := pl') postDotSubAtom rfl hlinkPost (endOff := 0x43c) (by decide)
        (P' := ptsTo accPtr .full (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dot e))) ∗
          ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗
          (zetaQuartersSep zetaBase ∗
           ptsTo a0Ptr .full (poly32Bytes (PolyVec128 a0)) ∗
           ptsTo a1Ptr .full (poly32Bytes (PolyVec128 a1)) ∗
           ptsTo a2Ptr .full (poly32Bytes (PolyVec128 a2)) ∗
           ptsTo (sp + 0x2110#64) .full (poly32Bytes (PolyVec128 s0)) ∗
           ptsTo (sp + 0x2310#64) .full (poly32Bytes (PolyVec128 s1)) ∗
           ptsTo (sp + 0x2510#64) .full (poly32Bytes (PolyVec128 s2)) ∗
           ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 s2))) ∗ R))
        ?_ rfl
      -- Step row tail (`0x43c .. 0x000` / `0x44c`, 4 insns)
      rcases hcE with ⟨hspE, hfpE, hx0E, hx11E, hx12E, hx13E, hx14E, hx15E, hx16E, hx17E, hx18E,
        hv0E, hv1E, hv2E⟩
      cases rbEnd; rename_i simdE; cases simdE
      dsimp only at hspE hfpE hx0E h1_E h8_E h9_E h10_E hx11E hx12E
      dsimp only at hx13E hx14E hx15E hx16E hx17E hx18E hv0E hv1E hv2E ⊢
      cases hspE.symm; cases h8_E.symm
      subst hfpE hx0E h1_E h9_E h10_E hx11E hx12E
      subst hx13E hx14E hx15E hx16E hx17E hx18E hv0E hv1E hv2E
      rcases hrow_case with ⟨hx9_lt, hcont_row⟩ | ⟨rfl, hcont_done⟩
      · rcases hx9_lt with rfl | rfl
        · ntt768_chunk_steps (latch := false) to 0x448
          sym_branch _hbr
          have he10 : Add.add (ePtr + 0x10#64) 0x200#64 = ePtr + 0x210#64 := by
            simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
          refine with_goal_regs ?_; intro rb'
          have hgoal := hcont_row rb'
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) he10
          unfold polyVec3Sep at hgoal; dsimp only at hgoal; rw [hs1_off, hs2_off] at hgoal
          exact Reaches.mono_pre (by sep_perm) hgoal
        · ntt768_chunk_steps (latch := false) to 0x448
          sym_branch _hbr
          have he10 : Add.add (ePtr + 0x10#64) 0x200#64 = ePtr + 0x210#64 := by
            simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
          refine with_goal_regs ?_; intro rb'
          have hgoal := hcont_row rb'
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) he10
          unfold polyVec3Sep at hgoal; dsimp only at hgoal; rw [hs1_off, hs2_off] at hgoal
          exact Reaches.mono_pre (by sep_perm) hgoal
      · ntt768_chunk_steps (latch := false) to 0x448
        sym_branch _hbr
        refine with_goal_regs ?_; intro rb'
        have hgoal := hcont_done rb' rfl rfl
        unfold polyVec3Sep at hgoal; dsimp only at hgoal; rw [hs1_off, hs2_off] at hgoal
        exact Reaches.mono_pre (by sep_perm) hgoal
    exact Reaches.mono_pre (by sep_perm) hpost_init
  exact Reaches.mono_pre (by sep_perm) hrow0

theorem step_trackC : TrackCContract := by
  intro onExit pl _hpl sp aMat sHat eHat aMat16 sHat16 eHat16 rb2 R post
    hsp16 _hsp_bnd hrb_sp hrb_fp haMat hsHat heHat hcont
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_trackC_ctx pl)) ?_
  have hsetup : Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65d0#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb2 ∗
       (RODataAtomLoaded zetaAtom pl ∗ FromSeedLoadedCtx pl ∗
        ptsTo (sp + 0x08d0#64) .full (List.replicate 0x0600 0#8) ∗
        aMat9Sep sp .full aMat16 ∗
        polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsToUninit (sp + 0x2730#64) 0x0200 ∗
        polyVec3Sep (sp + 0x4410#64) .full eHat16 ∗ R)) post := by
    cases rb2; rename_i simd2; cases simd2
    dsimp only at hrb_sp hrb_fp ⊢
    cases hrb_sp.symm; subst hrb_fp
    kp_steps 19
    simp only [bv64_add_eq, AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
      (reaches_with_scratch512 (scratchPtr := sp + 0x2730#64) fun sInit => ?_)
    refine with_goal_regs ?_; intro rbSetup
    refine Reaches.mono_pre (by sep_cancel)
      (reaches_enter_named_subAtom_zetaQ (atom := generateKeypairAtom) (pl := pl) (rb := rbSetup)
        (P := ptsTo (sp + 0x2730#64) .full (poly32Bytes sInit) ∗
          FromSeedLoadedCtx pl ∗
          ptsTo (sp + 0x08d0#64) .full (List.replicate 0x0600 0#8) ∗
          aMat9Sep sp .full aMat16 ∗
          polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
          polyVec3Sep (sp + 0x4410#64) .full eHat16 ∗ R)
        (start := 0x6620) (len := 0x44c) thatBodySubAtom rfl generateKeypairAtom_len
        thatBodyBytes_eq (fun pl' hlink => ?_)
        (by decide) (by decide) FromSeedKpStep.kpAlign_ok (by decide) thatBodyRel_ok)
    rw [split_zero_1536 (sp + 0x08d0#64)]
    unfold aMat9Sep
    unfold polyVec3Sep
    have ht1_off : (sp + 0x08d0#64) + 0x0200#64 = sp + 0x0ad0#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ht2_off : (sp + 0x08d0#64) + 0x0400#64 = sp + 0x0cd0#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have he1_off : (sp + 0x4410#64) + 0x0200#64 = sp + 0x4610#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have he2_off : (sp + 0x4410#64) + 0x0400#64 = sp + 0x4810#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hsHat_fn : (fun j : Fin 3 => match j with | 0 => sHat16 0 | 1 => sHat16 1 | 2 => sHat16 2) = sHat16 := by
      funext j
      match j with
      | ⟨0, hj⟩ => exact congrArg sHat16 (Fin.ext rfl)
      | ⟨1, hj⟩ => exact congrArg sHat16 (Fin.ext rfl)
      | ⟨2, hj⟩ => exact congrArg sHat16 (Fin.ext rfl)
    rw [ht1_off, ht2_off, he1_off, he2_off]
    -- Row i = 0
    refine Reaches.mono_pre (by unfold polyVec3Sep; rw [hsHat_fn]; sep_cancel; exact AtomSep.Entails.refl _)
      (step_row_iter (pl' := pl') (sp := sp) (zetaBase := pl.atomAddr zetaAtom.id)
        (x1v := 0#64) (x8v := 0x10#64) (x9v := 0x600#64) (rb := rbSetup)
        (accPtr := sp + 0x08d0#64) (a0Ptr := sp + 0x0ed0#64)
        (a1Ptr := sp + 0x10d0#64) (a2Ptr := sp + 0x12d0#64) (ePtr := sp + 0x4410#64)
        (a0 := aMat16 0 0) (a1 := aMat16 0 1) (a2 := aMat16 0 2)
        (s0 := sHat16 0) (s1 := sHat16 1) (s2 := sHat16 2) (e := eHat16 0)
        (accInit := PolyVec128 zeroPoly16) (sInit := sInit) hsp16
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl rfl rfl (by dsimp only [rbSetup]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by rw [show (0#64 : BitVec 64) <<< 9 = 0#64 from rfl, BitVec.add_zero])
        rfl
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (Or.inl ⟨Or.inl rfl, fun rbR1 hcR1 h1_r1 h8_r1 h9_r1 h10_r1 => ?_⟩))
    -- Row i = 1
    refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
      (step_row_iter (pl' := pl')
        (accPtr := sp + 0x0ad0#64) (a0Ptr := sp + 0x14d0#64)
        (a1Ptr := sp + 0x16d0#64) (a2Ptr := sp + 0x18d0#64) (ePtr := sp + 0x4610#64)
        (a0 := aMat16 1 0) (a1 := aMat16 1 1) (a2 := aMat16 1 2)
        (s0 := sHat16 0) (s1 := sHat16 1) (s2 := sHat16 2) (e := eHat16 1)
        (accInit := PolyVec128 zeroPoly16)
        (sInit := PolyVec128 (neonPolyNttMul16 (aMat16 0 2) (sHat16 2))) hsp16
        hcR1 h1_r1 h8_r1 h9_r1
        (by rw [h10_r1]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by rw [show (0#64 + 1#64 : BitVec 64) <<< 9 = 0x200#64 from rfl]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (Or.inl ⟨Or.inr rfl, fun rbR2 hcR2 h1_r2 h8_r2 h9_r2 h10_r2 => ?_⟩))
    -- Row i = 2
    refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _)
      (step_row_iter (pl' := pl')
        (accPtr := sp + 0x0cd0#64) (a0Ptr := sp + 0x1ad0#64)
        (a1Ptr := sp + 0x1cd0#64) (a2Ptr := sp + 0x1ed0#64) (ePtr := sp + 0x4810#64)
        (a0 := aMat16 2 0) (a1 := aMat16 2 1) (a2 := aMat16 2 2)
        (s0 := sHat16 0) (s1 := sHat16 1) (s2 := sHat16 2) (e := eHat16 2)
        (accInit := PolyVec128 zeroPoly16)
        (sInit := PolyVec128 (neonPolyNttMul16 (aMat16 1 2) (sHat16 2))) hsp16
        hcR2 h1_r2 h8_r2 h9_r2
        (by rw [h10_r2]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by rw [show (0#64 + 1#64 + 1#64 : BitVec 64) <<< 9 = 0x400#64 from rfl]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (Or.inr ⟨rfl, fun rbDone hspD hfpD => ?_⟩))
    rw [hsHat_fn]
    let t0 := neonToStdAddBarrett16 (neonDot3Poly16 (aMat16 0 0) (aMat16 0 1) (aMat16 0 2) (sHat16 0) (sHat16 1) (sHat16 2)) (eHat16 0)
    let t1 := neonToStdAddBarrett16 (neonDot3Poly16 (aMat16 1 0) (aMat16 1 1) (aMat16 1 2) (sHat16 0) (sHat16 1) (sHat16 2)) (eHat16 1)
    let t2 := neonToStdAddBarrett16 (neonDot3Poly16 (aMat16 2 0) (aMat16 2 1) (aMat16 2 2) (sHat16 0) (sHat16 1) (sHat16 2)) (eHat16 2)
    let tHat16 : Fin 3 → Poly16 := fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rbDone ∗
        zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
        CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        (FromSeedLoadedCtx pl ∗
         ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 t0)) ∗
         ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 t1)) ∗
         ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 t2)) ∗
         aMat9Sep sp .full aMat16 ∗
         polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 (aMat16 2 2) (sHat16 2)))) ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (eHat16 0))) ∗
         ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (eHat16 1))) ∗
         ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (eHat16 2))) ∗ R))
      (by unfold aMat9Sep polyVec3Sep; sep_cancel) ?_
    refine reaches_exit_named_subAtom_zetaQ (atom := generateKeypairAtom) (pl := pl) thatBodySubAtom rfl hlink (endOff := 0x6a6c) (by decide)
      (P' := FromSeedLoadedCtx pl ∗
        ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 t0)) ∗
        ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 t1)) ∗
        ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 t2)) ∗
        aMat9Sep sp .full aMat16 ∗
        polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 (aMat16 2 2) (sHat16 2)))) ∗
        ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (eHat16 0))) ∗
        ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (eHat16 1))) ∗
        ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (eHat16 2))) ∗ R)
      ?_ rfl
    refine Reaches.mono_pre (by
      unfold polyVec3Sep; dsimp only [tHat16]; rw [ht1_off, ht2_off, he1_off, he2_off]; sep_perm)
      (reaches_restore_scratch512
        (scratchPtr := sp + 0x2730#64)
        (f := PolyVec128 (neonPolyNttMul16 (aMat16 2 2) (sHat16 2)))
        (P := (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl) ∗
          (FromSeedLoadedCtx pl ∗ regsOwn rbDone ∗
           polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
           aMat9Sep sp .full aMat16 ∗
           polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
           polyVec3Sep (sp + 0x4410#64) .full eHat16 ∗ R)) ?_)
    refine Reaches.mono_pre
      (AtomSep.sepConj_mono_right _ (sepConj_elim_right _ _)) ?_
    refine Reaches.mono_pre (by sep_perm) (hcont rbDone tHat16 hspD hfpD ?_)
    intro ⟨i, hi⟩
    have hs0_b := polyBounded16_mono (by decide : (1664 : Int) ≤ 4095) (hsHat 0).1
    have hs1_b := polyBounded16_mono (by decide : (1664 : Int) ≤ 4095) (hsHat 1).1
    have hs2_b := polyBounded16_mono (by decide : (1664 : Int) ≤ 4095) (hsHat 2).1
    rcases i with _ | _ | _ | i <;> try omega
    · have ha0_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 0 0).1
      have ha1_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 0 1).1
      have ha2_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 0 2).1
      have hr := neonThatRow_spec ha0_b ha1_b ha2_b hs0_b hs1_b hs2_b (heHat 0).1
        (haMat 0 0).2 (haMat 0 1).2 (haMat 0 2).2 (hsHat 0).2 (hsHat 1).2 (hsHat 2).2 (heHat 0).2
      simpa [tHat16, t0, Array.getD] using hr
    · have ha0_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 1 0).1
      have ha1_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 1 1).1
      have ha2_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 1 2).1
      have hr := neonThatRow_spec ha0_b ha1_b ha2_b hs0_b hs1_b hs2_b (heHat 1).1
        (haMat 1 0).2 (haMat 1 1).2 (haMat 1 2).2 (hsHat 0).2 (hsHat 1).2 (hsHat 2).2 (heHat 1).2
      simpa [tHat16, t1, Array.getD] using hr
    · have ha0_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 2 0).1
      have ha1_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 2 1).1
      have ha2_b := polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat 2 2).1
      have hr := neonThatRow_spec ha0_b ha1_b ha2_b hs0_b hs1_b hs2_b (heHat 2).1
        (haMat 2 0).2 (haMat 2 1).2 (haMat 2 2).2 (hsHat 0).2 (hsHat 1).2 (hsHat 2).2 (heHat 2).2
      simpa [tHat16, t2, Array.getD] using hr
  exact Reaches.mono_pre (by sep_perm) hsetup

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThat
