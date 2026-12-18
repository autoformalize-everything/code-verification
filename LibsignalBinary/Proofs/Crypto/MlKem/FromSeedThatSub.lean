/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Track C Column Driver (`+0x6674 .. +0x69cc`) (`FromSeedThatSub`)

Combines scratch zeroing (`0x054 .. 0x0e8`), `step_ntt_mul_all` (`FromSeedThatMul`, `0x0e8 .. 0x220`),
and `polyAdd16` accumulation (`0x220 .. 0x3ac`) on `thatBodySubAtom` (`+0x6620 .. +0x6a6c` of
`generateKeypairAtom`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatSub

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs Reaches regsOwn ptsTo ptsTo_append bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  poly32Bytes reaches_enter_named_subAtom reaches_exit_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  polyQ0Bytes polyQ1Bytes polyQ2Bytes polyQ3Bytes ptsTo_poly32Bytes_quarters
  poly32Bytes_add_eq zetaQuartersSep
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 (
  readReg64_gpr2 bv64_add_eq mono_ptsTo_bytes with_goal_regs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul (
  nttMulSubAtom ThatConsts step_ntt_mul_all
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)

attribute [local simp] readReg64_gpr2 bv64_add_eq

@[expose] def thatBodyBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6620 0x44c

@[expose] def thatBodySubAtom : CodeAtom := subAtom 4300 thatBodyBytes
#derive_code_word_tree thatBodySubAtom

theorem thatBodySubAtom_len : thatBodySubAtom.bytes.length = 0x44c := rfl

private theorem ptsTo_slots8 (addr : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) :
    ptsTo addr dq
      (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
       ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    (ptsTo addr dq (leBytes128 v0) ∗
     ptsTo (addr + 0x10#64) dq (leBytes128 v1) ∗
     ptsTo (addr + 0x20#64) dq (leBytes128 v2) ∗
     ptsTo (addr + 0x30#64) dq (leBytes128 v3) ∗
     ptsTo (addr + 0x40#64) dq (leBytes128 v4) ∗
     ptsTo (addr + 0x50#64) dq (leBytes128 v5) ∗
     ptsTo (addr + 0x60#64) dq (leBytes128 v6) ∗
     ptsTo (addr + 0x70#64) dq (leBytes128 v7)) := by
  have hp : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 0x20 := by intro a b; simp
  have hh : ∀ a b c d : BitVec 128,
      ((leBytes128 a ++ leBytes128 b) ++ (leBytes128 c ++ leBytes128 d)).length = 0x40 := by
    intro a b c d; simp
  rw [ptsTo_append (bs1 := (leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) (by simp), hh,
      ptsTo_append (bs1 := leBytes128 v0 ++ leBytes128 v1) (by simp), hp,
      ptsTo_append (bs1 := leBytes128 v4 ++ leBytes128 v5) (by simp), hp,
      ptsTo_append (bs1 := leBytes128 v0) (by simp),
      ptsTo_append (bs1 := leBytes128 v2) (by simp),
      ptsTo_append (bs1 := leBytes128 v4) (by simp),
      ptsTo_append (bs1 := leBytes128 v6) (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

private theorem ptsTo_poly32_slots (addr : BitVec 64) (dq : Dfrac) (f : Fin 32 → BitVec 128) :
    ptsTo addr dq (poly32Bytes f) =
      ((ptsTo addr dq (leBytes128 (f 0)) ∗ ptsTo (addr + 0x10#64) dq (leBytes128 (f 1)) ∗
        ptsTo (addr + 0x20#64) dq (leBytes128 (f 2)) ∗ ptsTo (addr + 0x30#64) dq (leBytes128 (f 3)) ∗
        ptsTo (addr + 0x40#64) dq (leBytes128 (f 4)) ∗ ptsTo (addr + 0x50#64) dq (leBytes128 (f 5)) ∗
        ptsTo (addr + 0x60#64) dq (leBytes128 (f 6)) ∗ ptsTo (addr + 0x70#64) dq (leBytes128 (f 7))) ∗
       (ptsTo (addr + 0x80#64) dq (leBytes128 (f 8)) ∗ ptsTo (addr + 0x90#64) dq (leBytes128 (f 9)) ∗
        ptsTo (addr + 0xa0#64) dq (leBytes128 (f 10)) ∗ ptsTo (addr + 0xb0#64) dq (leBytes128 (f 11)) ∗
        ptsTo (addr + 0xc0#64) dq (leBytes128 (f 12)) ∗ ptsTo (addr + 0xd0#64) dq (leBytes128 (f 13)) ∗
        ptsTo (addr + 0xe0#64) dq (leBytes128 (f 14)) ∗ ptsTo (addr + 0xf0#64) dq (leBytes128 (f 15))) ∗
       (ptsTo (addr + 0x100#64) dq (leBytes128 (f 16)) ∗ ptsTo (addr + 0x110#64) dq (leBytes128 (f 17)) ∗
        ptsTo (addr + 0x120#64) dq (leBytes128 (f 18)) ∗ ptsTo (addr + 0x130#64) dq (leBytes128 (f 19)) ∗
        ptsTo (addr + 0x140#64) dq (leBytes128 (f 20)) ∗ ptsTo (addr + 0x150#64) dq (leBytes128 (f 21)) ∗
        ptsTo (addr + 0x160#64) dq (leBytes128 (f 22)) ∗ ptsTo (addr + 0x170#64) dq (leBytes128 (f 23))) ∗
       (ptsTo (addr + 0x180#64) dq (leBytes128 (f 24)) ∗ ptsTo (addr + 0x190#64) dq (leBytes128 (f 25)) ∗
        ptsTo (addr + 0x1a0#64) dq (leBytes128 (f 26)) ∗ ptsTo (addr + 0x1b0#64) dq (leBytes128 (f 27)) ∗
        ptsTo (addr + 0x1c0#64) dq (leBytes128 (f 28)) ∗ ptsTo (addr + 0x1d0#64) dq (leBytes128 (f 29)) ∗
        ptsTo (addr + 0x1e0#64) dq (leBytes128 (f 30)) ∗ ptsTo (addr + 0x1f0#64) dq (leBytes128 (f 31)))) := by
  rw [ptsTo_poly32Bytes_quarters addr dq f]
  dsimp only [polyQ0Bytes, polyQ1Bytes, polyQ2Bytes, polyQ3Bytes]
  rw [ptsTo_slots8 addr dq, ptsTo_slots8 (addr + 0x80#64) dq,
      ptsTo_slots8 (addr + 0x100#64) dq, ptsTo_slots8 (addr + 0x180#64) dq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem reaches_fold_slots32 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v00 v01 v02 v03 v04 v05 v06 v07 v08 v09 v10 v11 v12 v13 v14 v15
     v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 128}
    {bs2 : List (BitVec 8)} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hbs :
      ((((leBytes128 v00 ++ leBytes128 v01) ++ (leBytes128 v02 ++ leBytes128 v03)) ++
        ((leBytes128 v04 ++ leBytes128 v05) ++ (leBytes128 v06 ++ leBytes128 v07))) ++
       (((leBytes128 v08 ++ leBytes128 v09) ++ (leBytes128 v10 ++ leBytes128 v11)) ++
        ((leBytes128 v12 ++ leBytes128 v13) ++ (leBytes128 v14 ++ leBytes128 v15)))) ++
      ((((leBytes128 v16 ++ leBytes128 v17) ++ (leBytes128 v18 ++ leBytes128 v19)) ++
        ((leBytes128 v20 ++ leBytes128 v21) ++ (leBytes128 v22 ++ leBytes128 v23))) ++
       (((leBytes128 v24 ++ leBytes128 v25) ++ (leBytes128 v26 ++ leBytes128 v27)) ++
        ((leBytes128 v28 ++ leBytes128 v29) ++ (leBytes128 v30 ++ leBytes128 v31)))) = bs2)
    (hcont : Reaches onExit pc (ptsTo addr .full bs2 ∗ Q) post)
    (hperm : P ⊢
      ((ptsTo addr .full (leBytes128 v00) ∗ ptsTo (addr + 0x10#64) .full (leBytes128 v01) ∗
        ptsTo (addr + 0x20#64) .full (leBytes128 v02) ∗ ptsTo (addr + 0x30#64) .full (leBytes128 v03) ∗
        ptsTo (addr + 0x40#64) .full (leBytes128 v04) ∗ ptsTo (addr + 0x50#64) .full (leBytes128 v05) ∗
        ptsTo (addr + 0x60#64) .full (leBytes128 v06) ∗ ptsTo (addr + 0x70#64) .full (leBytes128 v07)) ∗
       (ptsTo (addr + 0x80#64) .full (leBytes128 v08) ∗ ptsTo (addr + 0x90#64) .full (leBytes128 v09) ∗
        ptsTo (addr + 0xa0#64) .full (leBytes128 v10) ∗ ptsTo (addr + 0xb0#64) .full (leBytes128 v11) ∗
        ptsTo (addr + 0xc0#64) .full (leBytes128 v12) ∗ ptsTo (addr + 0xd0#64) .full (leBytes128 v13) ∗
        ptsTo (addr + 0xe0#64) .full (leBytes128 v14) ∗ ptsTo (addr + 0xf0#64) .full (leBytes128 v15)) ∗
       (ptsTo (addr + 0x100#64) .full (leBytes128 v16) ∗ ptsTo (addr + 0x110#64) .full (leBytes128 v17) ∗
        ptsTo (addr + 0x120#64) .full (leBytes128 v18) ∗ ptsTo (addr + 0x130#64) .full (leBytes128 v19) ∗
        ptsTo (addr + 0x140#64) .full (leBytes128 v20) ∗ ptsTo (addr + 0x150#64) .full (leBytes128 v21) ∗
        ptsTo (addr + 0x160#64) .full (leBytes128 v22) ∗ ptsTo (addr + 0x170#64) .full (leBytes128 v23)) ∗
       (ptsTo (addr + 0x180#64) .full (leBytes128 v24) ∗ ptsTo (addr + 0x190#64) .full (leBytes128 v25) ∗
        ptsTo (addr + 0x1a0#64) .full (leBytes128 v26) ∗ ptsTo (addr + 0x1b0#64) .full (leBytes128 v27) ∗
        ptsTo (addr + 0x1c0#64) .full (leBytes128 v28) ∗ ptsTo (addr + 0x1d0#64) .full (leBytes128 v29) ∗
        ptsTo (addr + 0x1e0#64) .full (leBytes128 v30) ∗ ptsTo (addr + 0x1f0#64) .full (leBytes128 v31))) ∗ Q := by
        sep_cancel; exact AtomSep.Entails.refl _) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have h1 := ptsTo_slots8 (addr + 0x80#64) .full v08 v09 v10 v11 v12 v13 v14 v15
  have h2 := ptsTo_slots8 (addr + 0x100#64) .full v16 v17 v18 v19 v20 v21 v22 v23
  have h3 := ptsTo_slots8 (addr + 0x180#64) .full v24 v25 v26 v27 v28 v29 v30 v31
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
  rw [← ptsTo_slots8 addr .full v00 v01 v02 v03 v04 v05 v06 v07, ← h1, ← h2, ← h3]
  have hm :
      (ptsTo addr .full
        (((leBytes128 v00 ++ leBytes128 v01) ++ (leBytes128 v02 ++ leBytes128 v03)) ++
         ((leBytes128 v04 ++ leBytes128 v05) ++ (leBytes128 v06 ++ leBytes128 v07))) ∗
       ptsTo (addr + 0x80#64) .full
        (((leBytes128 v08 ++ leBytes128 v09) ++ (leBytes128 v10 ++ leBytes128 v11)) ++
         ((leBytes128 v12 ++ leBytes128 v13) ++ (leBytes128 v14 ++ leBytes128 v15))) ∗
       ptsTo (addr + 0x100#64) .full
        (((leBytes128 v16 ++ leBytes128 v17) ++ (leBytes128 v18 ++ leBytes128 v19)) ++
         ((leBytes128 v20 ++ leBytes128 v21) ++ (leBytes128 v22 ++ leBytes128 v23))) ∗
       ptsTo (addr + 0x180#64) .full
        (((leBytes128 v24 ++ leBytes128 v25) ++ (leBytes128 v26 ++ leBytes128 v27)) ++
         ((leBytes128 v28 ++ leBytes128 v29) ++ (leBytes128 v30 ++ leBytes128 v31)))) =
      ptsTo addr .full bs2 := by
    rw [← hbs]
    have hq : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 128,
        (((leBytes128 a0 ++ leBytes128 a1) ++ (leBytes128 a2 ++ leBytes128 a3)) ++
         ((leBytes128 a4 ++ leBytes128 a5) ++ (leBytes128 a6 ++ leBytes128 a7))).length = 0x80 := by
      intros; simp
    have hh : ∀ q0 q1 : List (BitVec 8), q0.length = 0x80 → q1.length = 0x80 →
        (q0 ++ q1).length = 0x100 := by intros _ _ l0 l1; simp [l0, l1]
    rw [ptsTo_append (bs1 :=
          ((((leBytes128 v00 ++ leBytes128 v01) ++ (leBytes128 v02 ++ leBytes128 v03)) ++
            ((leBytes128 v04 ++ leBytes128 v05) ++ (leBytes128 v06 ++ leBytes128 v07))) ++
           (((leBytes128 v08 ++ leBytes128 v09) ++ (leBytes128 v10 ++ leBytes128 v11)) ++
            ((leBytes128 v12 ++ leBytes128 v13) ++ (leBytes128 v14 ++ leBytes128 v15)))))
          (by rw [hh _ _ (hq ..) (hq ..), hh _ _ (hq ..) (hq ..)]; decide),
        hh _ _ (hq ..) (hq ..),
        ptsTo_append (bs1 :=
          (((leBytes128 v00 ++ leBytes128 v01) ++ (leBytes128 v02 ++ leBytes128 v03)) ++
           ((leBytes128 v04 ++ leBytes128 v05) ++ (leBytes128 v06 ++ leBytes128 v07))))
          (by rw [hq, hq]; decide),
        hq,
        ptsTo_append (bs1 :=
          (((leBytes128 v16 ++ leBytes128 v17) ++ (leBytes128 v18 ++ leBytes128 v19)) ++
           ((leBytes128 v20 ++ leBytes128 v21) ++ (leBytes128 v22 ++ leBytes128 v23))))
          (by rw [hq, hq]; decide),
        hq]
    simp only [BitVec.add_assoc]; sep_perm
  refine Reaches.mono_pre ?_ hcont
  rw [← hm]; sep_frame

private theorem step_zero_2730 {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr : BitVec 64}
    {x1v x2v x4v x8v x9v x10v : BitVec 64} (sInit : Fin 32 → BitVec 128)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v) (hx3 : rb.x3 = accPtr) (hx4 : rb.x4 = x4v)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hcont : ∀ rb' : MachineRegs,
      ThatConsts sp zetaBase rb' →
      rb'.x1 = x1v → rb'.x2 = x2v + 0x200#64 → rb'.x3 = accPtr → rb'.x4 = x4v →
      rb'.x5 = 0#64 → rb'.x6 = sp + 0x08d0#64 + x2v → rb'.x7 = sp + 0x08d0#64 + x4v →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x19 = zetaBase + 134#64 →
      Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x0e8#64)
        (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes (fun _ => 0#128)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x054#64)
      (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes sInit) ∗ R) post := by
  have _hsp_al : ((sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 sp).mpr hsp16
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx1.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
  cases hx8.symm; cases hx9.symm; cases hx10.symm
  subst hfp hx0 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2
  rw [ptsTo_poly32_slots (sp + 0x2730#64) .full sInit]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ntt768_chunk_steps (latch := false) to 0x0e8
  refine reaches_fold_slots32 (addr := sp + 0x2730#64) (bs2 := poly32Bytes (fun _ => 0#128)) rfl ?_
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact AtomSep.Entails.refl _)
  refine with_goal_regs ?_; intro rb'
  exact Reaches.mono_pre (by sep_perm)
    (hcont rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl (by simp +zetaDelta) rfl rfl rfl (by simp +zetaDelta) (by simp +zetaDelta) rfl rfl rfl rfl)

private theorem poly32Bytes_def32 (f : Fin 32 → BitVec 128) :
    ((((leBytes128 (f 0) ++ leBytes128 (f 1)) ++ (leBytes128 (f 2) ++ leBytes128 (f 3))) ++
      ((leBytes128 (f 4) ++ leBytes128 (f 5)) ++ (leBytes128 (f 6) ++ leBytes128 (f 7)))) ++
     (((leBytes128 (f 8) ++ leBytes128 (f 9)) ++ (leBytes128 (f 10) ++ leBytes128 (f 11))) ++
      ((leBytes128 (f 12) ++ leBytes128 (f 13)) ++ (leBytes128 (f 14) ++ leBytes128 (f 15))))) ++
    ((((leBytes128 (f 16) ++ leBytes128 (f 17)) ++ (leBytes128 (f 18) ++ leBytes128 (f 19))) ++
      ((leBytes128 (f 20) ++ leBytes128 (f 21)) ++ (leBytes128 (f 22) ++ leBytes128 (f 23)))) ++
     (((leBytes128 (f 24) ++ leBytes128 (f 25)) ++ (leBytes128 (f 26) ++ leBytes128 (f 27))) ++
      ((leBytes128 (f 28) ++ leBytes128 (f 29)) ++ (leBytes128 (f 30) ++ leBytes128 (f 31))))) =
    poly32Bytes f := rfl

attribute [local irreducible] PolyVec128 neonPolyNttMul16 polyAdd16 poly32Bytes

private theorem step_col_add_body {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr : BitVec 64}
    {x1v x2v x4v x8v x9v x10v : BitVec 64} {prod acc : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v + 0x200#64) (hx3 : rb.x3 = accPtr) (hx4 : rb.x4 = x4v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (hj_case :
      (x2v = 0#64 ∨ x2v = 0x200#64) ∧
        (∀ rb' : MachineRegs,
          ThatConsts sp zetaBase rb' →
          rb'.x1 = x1v → rb'.x2 = x2v + 0x200#64 → rb'.x3 = accPtr →
          rb'.x4 = x4v + 0x200#64 → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x054#64)
            (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
             ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post)
      ∨
      x2v = 0x400#64 ∧
        (∀ rb' : MachineRegs,
          ThatConsts sp zetaBase rb' →
          rb'.x1 = x1v → rb'.x3 = accPtr →
          rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x3ac#64)
            (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
             ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post)) :
    Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x220#64)
      (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post := by
  have _hsp_al : ((sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 sp).mpr hsp16
  rcases hc with ⟨hsp, hfp, hx0, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10 hx11 hx12
  dsimp only at hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3 ⊢
  cases hsp.symm; cases hx1.symm; cases hx3.symm; cases hx4.symm
  cases hx8.symm; cases hx9.symm; cases hx10.symm
  subst hfp hx0 hx2 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hv0 hv1 hv2 hv3
  rw [ptsTo_poly32_slots accPtr .full (PolyVec128 acc),
      ptsTo_poly32_slots (sp + 0x2730#64) .full (PolyVec128 prod)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x3a8
  detach_let_vals
  refine reaches_fold_slots32 (addr := accPtr)
    (bs2 := poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ?_ ?_
  · subst_detached_lets; exact poly32Bytes_add_eq prod acc
  · refine reaches_fold_slots32 (addr := sp + 0x2730#64)
      (bs2 := poly32Bytes (PolyVec128 prod)) (poly32Bytes_def32 (PolyVec128 prod)) ?_
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact AtomSep.Entails.refl _)
    subst_detached_lets
    rcases hj_case with ⟨hx2_lt, hcont_lt⟩ | ⟨rfl, hcont_eq⟩
    · rcases hx2_lt with rfl | rfl
      · sym_branch hbr
        swap
        · simp +zetaDelta at hbr
        refine with_goal_regs ?_; intro rb'
        exact Reaches.mono_pre (by sep_perm)
          (hcont_lt rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            rfl (by simp +zetaDelta) rfl (by simp +zetaDelta) rfl rfl rfl rfl)
      · sym_branch hbr
        swap
        · simp +zetaDelta at hbr
        refine with_goal_regs ?_; intro rb'
        exact Reaches.mono_pre (by sep_perm)
          (hcont_lt rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            rfl (by simp +zetaDelta) rfl (by simp +zetaDelta) rfl rfl rfl rfl)
    · sym_branch hbr
      · simp +zetaDelta at hbr
      refine with_goal_regs ?_; intro rb'
      exact Reaches.mono_pre (by sep_perm)
        (hcont_eq rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rfl rfl rfl rfl rfl rfl)

/-- One complete column `j ∈ {0, 1, 2}` (`0x054 .. 0x054` for `j < 2`, `0x054 .. 0x3ac` for `j = 2`). -/
theorem step_col_iter {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr aCur bCur : BitVec 64}
    {x1v x2v x4v x8v x9v x10v : BitVec 64} {a b acc : Poly16} {sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : ThatConsts sp zetaBase rb)
    (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v) (hx3 : rb.x3 = accPtr) (hx4 : rb.x4 = x4v)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v)
    (haCur : sp + 0x08d0#64 + x4v = aCur)
    (hbCur : sp + 0x08d0#64 + x2v = bCur - 0x1840#64)
    (hj_case :
      (x2v = 0#64 ∨ x2v = 0x200#64) ∧
        (∀ rb' : MachineRegs,
          ThatConsts sp zetaBase rb' →
          rb'.x1 = x1v → rb'.x2 = x2v + 0x200#64 → rb'.x3 = accPtr →
          rb'.x4 = x4v + 0x200#64 → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x054#64)
            (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
             zetaQuartersSep zetaBase ∗
             ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
             ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
             ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post)
      ∨
      x2v = 0x400#64 ∧
        (∀ rb' : MachineRegs,
          ThatConsts sp zetaBase rb' →
          rb'.x1 = x1v → rb'.x3 = accPtr →
          rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x3ac#64)
            (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb' ∗
             zetaQuartersSep zetaBase ∗
             ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
             ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
             ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post)) :
    Reaches onExit (pl'.atomAddr thatBodySubAtom.id + 0x054#64)
      (CodeAtomLoaded thatBodySubAtom pl' ∗ regsOwn rb ∗
       zetaQuartersSep zetaBase ∗
       ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes sInit) ∗ R) post := by
  let prod := neonPolyNttMul16 a b
  refine Reaches.mono_pre (by sep_perm)
    (step_zero_2730 sInit
      (R := zetaQuartersSep zetaBase ∗ ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
        ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗ R)
      hsp16 hc hx1 hx2 hx3 hx4 hx8 hx9 hx10
      fun rbZ hcZ h1Z h2Z h3Z h4Z h5Z h6Z h7Z h8Z h9Z h10Z h19Z => ?_)
  refine reaches_enter_named_subAtom nttMulSubAtom rfl thatBodySubAtom_len
    (start := 0x0e8) (len := 0x138) (by decide +kernel) fun plMul hlinkMul => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_ntt_mul_all
      (R := CodeAtomLoaded thatBodySubAtom pl' ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗ R)
      (aCur := aCur) (bCur := bCur) (a := a) (b := b)
      hcZ h1Z h2Z h3Z h4Z h5Z (h6Z.trans hbCur) (h7Z.trans haCur) h8Z h9Z h10Z h19Z
      fun rbAdd hc4 h1_4 h2_4 h3_4 h4_4 hv3_4 h8_4 h9_4 h10_4 => ?_)
  refine reaches_exit_named_subAtom nttMulSubAtom rfl hlinkMul (endOff := 0x220) (by decide)
    (P' := ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
      ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 prod)) ∗
      (zetaQuartersSep zetaBase ∗ ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗ R)) ?_ (by sep_perm)
  refine step_col_add_body hsp16 hc4 h1_4 h2_4 h3_4 h4_4 hv3_4 h8_4 h9_4 h10_4 ?_
  rcases hj_case with ⟨hx2_lt, hcont_lt⟩ | ⟨hx2_eq, hcont_eq⟩
  · refine Or.inl ⟨hx2_lt, fun rb' hc' h1' h2' h3' h4' h8' h9' h10' hv3' => ?_⟩
    exact Reaches.mono_pre (by sep_perm) (hcont_lt rb' hc' h1' h2' h3' h4' h8' h9' h10' hv3')
  · refine Or.inr ⟨hx2_eq, fun rb' hc' h1' h3' h8' h9' h10' hv3' => ?_⟩
    exact Reaches.mono_pre (by sep_perm) (hcont_eq rb' hc' h1' h3' h8' h9' h10' hv3')

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatSub
