/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice

/-!
# Kyber-1024 `InvNTT` Loops (`len = 2`, `len = 4`) Across All 5 Sites (`Ntt1024InvLoops`)

Re-exports the shared `v` (`Ntt1024InvLoopsV`) and `dec u'` (`Ntt1024InvLoopsDecU`) loops and
proves the `enc u` `len = 2` (`+0x6bc0..+0x6c2c`) and `len = 4` (`+0x6c38..+0x6c94`)
`invert_ntt_montgomery` NEON loops (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoops

open Arm64 (word32OfBytesLE word64OfBytesLE leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Reaches MachineRegs regsOwn ptsToU32 ptsToU64 ptsToU128 sepConj sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16)
open LibsignalBinary.Generated.Crypto (cst16_off2720Atom cst16_off2730Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  polyPairRange polyVecSlots loopPairInv polyPairRange_snoc polyPairRange_uncons
  tbl_zetaAtom_layer2 tbl_zetaAtom_layer4
  invNttLayer2VecPair_eq_asm invNttLayer4VecPair_eq_asm
  polyVec128_neonInvNttStage16_len2 polyVec128_neonInvNttStage16_len4
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  zetaAtom_ptsToU64 zetaAtom_ptsToU32 reaches_cps_subslice_noRelocs step_invLoop16
  inv_addr16 inv_neg16 inv_step32_16a inv_step32_16b inv_sub8a inv_sub8b inv_sub4a inv_sub4b
  inv_ne_120_eq inv_ne_60_eq
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  encVL2_spec decVL2_spec dec1VL2_spec
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsV (
  encVL4_spec decVL4_spec dec1VL4_spec
)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoopsDecU (
  decUL2_spec decUL4_spec
)

private theorem cst16_ptsToU128 {atom : AtomSep.ObjLink.ObjDataAtom} {v : BitVec 128}
    (hrel : atom.relocs = []) (hlen : atom.bytes.length = atom.size)
    (hb : atom.bytes = leBytes128 v) (pl : LinkPlacement) :
    RODataAtomLoaded atom pl ⊢ ptsToU128 (pl.atomAddr atom.id) .discarded v := by
  have h := AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) hrel hlen
  rw [hb] at h; exact h

private theorem cst16_off2720_ptsToU128 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off2720Atom pl ⊢
      ptsToU128 (pl.atomAddr cst16_off2720Atom.id) .discarded
        0x01000100050405040302030207060706#128 :=
  cst16_ptsToU128 rfl (by decide +kernel) (by decide +kernel) pl

private theorem cst16_off2730_ptsToU128 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off2730Atom pl ⊢
      ptsToU128 (pl.atomAddr cst16_off2730Atom.id) .discarded
        0x01000100010001000302030203020302#128 :=
  cst16_ptsToU128 rfl (by decide +kernel) (by decide +kernel) pl

private theorem apply_hback_regs {onExit : ProcessOutcome → Prop}
    {pc1 pc2 : BitVec 64} {C K : SepProp} {rbMid : MachineRegs} {rest : SepProp}
    (Q : SepProp) {post : BitVec 64 → SepProp}
    (hback : ∀ S, Reaches onExit pc2 (K ∗ S) post → Reaches onExit pc1 (C ∗ S ∗ K) post)
    (heq : rest = Q ∗ K)
    (hcont : Reaches onExit pc2 (K ∗ regsOwn rbMid ∗ Q) post) :
    Reaches onExit pc1 (C ∗ regsOwn rbMid ∗ rest) post := by
  rw [heq, ← sepConj_assoc (regsOwn rbMid) Q K]
  exact hback (regsOwn rbMid ∗ Q) hcont

/-! ## 1. `enc u` `len = 2` (`+0x6bc0..+0x6c2c`) & `len = 4` (`+0x6c38..+0x6c94`) -/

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

private def winEncUL : List (BitVec 8) :=
  lit_slice_bytes% kyberEncapsNeonAtom 0x6bc0 0xd4

private theorem winEncUL_eq :
    winEncUL = (kyberEncapsNeonAtom.bytes.drop 0x6bc0).take 0xd4 :=
  fast_slice_eq rfl rfl

private theorem winEncUL_len : winEncUL.length = 0xd4 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem encUL_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x6bc0 ≤ start := by decide)
    (hbnd : start - 0x6bc0 + len ≤ 0xd4 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x6bc0) winEncUL)).isSome = true := by rfl) :
    sub = (kyberEncapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := winEncUL) (start := start - 0x6bc0) (len := len) hlen hm
  rw [winEncUL_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x6bc0 + (start - 0x6bc0) = start by omega] at hsub
  exact hsub

private theorem encUL_word32_eq {off : Nat} {w : BitVec 32}
    (hge : 0x6bc0 ≤ off := by decide)
    (hbnd : off - 0x6bc0 + 4 ≤ 0xd4 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x6bc0) winEncUL) = w := by rfl) :
    word32OfBytesLE kyberEncapsNeonAtom.bytes off = w := by
  have htake := encUL_slice_eq (sub := (winEncUL.drop (off - 0x6bc0)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, winEncUL_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((winEncUL.drop (off - 0x6bc0)).take 4) ((winEncUL.drop (off - 0x6bc0)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberEncapsNeonAtom.bytes off, ← htake]
  rw [AtomSep.Process.fastDropBytes_eq_drop] at h
  have hhead : word32OfBytesLE ((winEncUL.drop (off - 0x6bc0)).take 4) 0 =
      AtomSep.ObjLink.headWord4 (winEncUL.drop (off - 0x6bc0)) := by
    have hlen4 : 4 ≤ (winEncUL.drop (off - 0x6bc0)).length := by rw [List.length_drop, winEncUL_len]; omega
    rcases hd : winEncUL.drop (off - 0x6bc0) with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp [hd] at hlen4
    · simp [hd] at hlen4
    · simp [hd] at hlen4
    · simp [hd] at hlen4
    · rfl
  rw [hhead, h]

@[expose] def encUL2LdrAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4006 (lit_slice_bytes% kyberEncapsNeonAtom 0x6bc0 0x4)
theorem encUL2LdrAtom_len : encUL2LdrAtom.bytes.length = 0x4 := by decide +kernel
theorem encUL2LdrAtom_norel : encUL2LdrAtom.relocs = [] := rfl
theorem encUL2LdrAtom_align : Nat.max encUL2LdrAtom.align 4 % 4 = 0 := rfl

@[expose] def encUL2BodyAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4002 (lit_slice_bytes% kyberEncapsNeonAtom 0x6bc8 0x60)
theorem encUL2BodyAtom_len : encUL2BodyAtom.bytes.length = 0x60 := by decide +kernel
theorem encUL2BodyAtom_norel : encUL2BodyAtom.relocs = [] := rfl
theorem encUL2BodyAtom_align : Nat.max encUL2BodyAtom.align 4 % 4 = 0 := rfl

private theorem enc_w6bc4 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6bc4 = 0x3dc00002#32 :=
  encUL_word32_eq
private theorem enc_rel6bc4 :
    AtomSep.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6bc4 =
      some { offset := 0x6bc4, kind := .ldst128Lo12,
             target := .atom cst16_off2720Atom.id 0, addend := 0 } := by decide +kernel
private theorem enc_w6c28 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6c28 = 0x54fffcc1#32 :=
  encUL_word32_eq
private theorem enc_rel6c28 :
    AtomSep.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6c28 = none := by decide +kernel

@[expose] def InvEncUL2RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
  rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v18 = rb0.simd.v18 ∧
  rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧ rb.simd.v24 = rb0.simd.v24 ∧
  rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧ rb.simd.v30 = rb0.simd.v30 ∧
  rb.simd.v31 = rb0.simd.v31
theorem InvEncUL2RegsPreserved_refl (rb : MachineRegs) : InvEncUL2RegsPreserved rb rb := by simp [InvEncUL2RegsPreserved]
theorem InvEncUL2RegsPreserved_trans {a b c : MachineRegs} (h1 : InvEncUL2RegsPreserved a b) (h2 : InvEncUL2RegsPreserved b c) :
    InvEncUL2RegsPreserved a c := by simp only [InvEncUL2RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem encUL2_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (dot : Poly16) (hdot : dot.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx0 : rb.x0 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2720Atom.id))
    (hw1 : rb.x1.truncate 16 = 20159#16)
    (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 248#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv11 : rb.simd.v11 = dup8x16 1024#16) (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv18 : rb.simd.v18 = dup8x16 62209#16) (hv23 : rb.simd.v23 = dup8x16 0xf2ff#16)
    (hnext : ∀ rb', InvEncUL2RegsPreserved rb rb' →
      rb'.x9 = uBase + 528#64 → rb'.x15 = 120#64 →
      rb'.simd.v2 = 0x01000100050405040302030207060706#128 →
      rb'.simd.v17 = dup8x16 20159#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c2c#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 2 127 true dot).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
        polyVecSlots uBase .full dot ∗ R) post := by
  rw [← sepConj_assoc (RODataAtomLoaded zetaAtom pl) (RODataAtomLoaded cst16_off2720Atom pl)]
  refine step_invLoop16 InvEncUL2RegsPreserved_refl (fun _ _ _ => InvEncUL2RegsPreserved_trans)
    (PreMem := RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl)
    (Const := fun r => r.x0 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2720Atom.id) ∧
      r.x1.truncate 16 = 20159#16 ∧ r.x20 = pl.atomAddr zetaAtom.id ∧
      r.simd.v11 = dup8x16 1024#16 ∧ r.simd.v16 = dup8x16 3329#16 ∧
      r.simd.v18 = dup8x16 62209#16 ∧ r.simd.v23 = dup8x16 0xf2ff#16)
    (Var := fun i r => r.x9 = uBase + BitVec.ofNat 64 (32 * i + 16) ∧
      r.x15 = BitVec.ofNat 64 (248 - 8 * i))
    (Extra := fun _ r => r.simd.v2 = 0x01000100050405040302030207060706#128 ∧
      r.simd.v17 = dup8x16 20159#16)
    (fun _ _ hp hc => by simp only [InvEncUL2RegsPreserved] at hp; simp [hp, hc])
    (fun iter hiter rb ⟨hx0, hw1, hx20, hv11, hv16, hv18, hv23⟩ ⟨hx9, hx15⟩ hstep => ?_)
    ⟨hx0, hw1, hx20, hv11, hv16, hv18, hv23⟩ ⟨hx9, hx15⟩
    (fun rb' hp ⟨hx9', hx15'⟩ ⟨hv2', hv17'⟩ => by
      rw [sepConj_assoc (RODataAtomLoaded zetaAtom pl)]; exact hnext rb' hp hx9' hx15' hv2' hv17')
  rw [sepConj_assoc (RODataAtomLoaded zetaAtom pl)]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, inv_addr16 uBase iter, ← inv_neg16 iter hiter,
      AtomSep.extract_pers_eq (zetaAtom_ptsToU64 pl hiter),
      AtomSep.extract_pers_eq (cst16_off2720_ptsToU128 pl)]
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  cases sv
  dsimp only at hx0 hw1 hx9 hx15 hx20 hv11 hv16 hv18 hv23 ⊢
  subst hx0; subst hx9; subst hx15; subst hx20; subst hv11; subst hv16; subst hv18; subst hv23
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL2LdrAtom.bytes)
    (idx := 4006) (start := 0x6bc0) (len := 0x4) (endOff := 0x6bc4)
    (hbs := encUL_slice_eq) (hcps := fun plCode0 hback0 => ?_)
  have hldr0 : subAtom 4006 encUL2LdrAtom.bytes = encUL2LdrAtom := rfl
  rw [hldr0] at hback0 ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode0.atomAddr encUL2LdrAtom.id)).symm]
  sym_inv_seg encUL2LdrAtom encUL2LdrAtom_len encUL2LdrAtom_norel encUL2LdrAtom_align to 0x4
  refine apply_hback_regs
    (ptsToU128 (pl.atomAddr cst16_off2720Atom.id) .discarded
        0x01000100050405040302030207060706#128 ∗
      ptsToU64 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * iter)) .discarded
        (word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)) ∗
      RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl ∗
      polyPairRange uBase .full (neonInvNttStage16 2 127 true dot).1 0 iter ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600)) .full
        (PolyVec128 dot ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) + 16#64) .full
        (PolyVec128 dot ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      polyPairRange uBase .full dot (iter + 1) (15 - iter) ∗ R)
    hback0 (by sep_perm) ?_
  dsimp only [ptsToU128]
  refine AtomSep.step_atom_ldstLo12_memRead (atom := kyberEncapsNeonAtom) (pl := pl)
    (off := 0x6bc4) (scale := 4) (width := 16)
    (inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 0#5) (pl.atomAddr cst16_off2720Atom.id &&& 0xfff#64)))
    AtomSep.Entails.rfl enc_rel6bc4 rfl (by decide)
    (by rw [enc_w6bc4]; dsimp only; simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget_zero,
          AtomSep.ObjLink.LinkPlacement.targetBase_atom_zero]; rfl) rfl ?_ (by decide) rfl ?_
  · exact congrArg (fun a => some (a, 16))
      (AtomSep.Pure.pageOf_add_lo12Of (pl.atomAddr cst16_off2720Atom.id))
  change Reaches onExit _ (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn _ ∗
    ptsToU128 (pl.atomAddr cst16_off2720Atom.id) .discarded
      0x01000100050405040302030207060706#128 ∗ _) post
  rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc4#64) + 4#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc8#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL2BodyAtom.bytes)
    (idx := 4002) (start := 0x6bc8) (len := 0x60) (endOff := 0x6c28)
    (hbs := encUL_slice_eq) (hcps := fun plCode hback => ?_)
  have hbody : subAtom 4002 encUL2BodyAtom.bytes = encUL2BodyAtom := rfl
  rw [hbody] at hback ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode.atomAddr encUL2BodyAtom.id)).symm]
  sym_inv_seg encUL2BodyAtom encUL2BodyAtom_len encUL2BodyAtom_norel encUL2BodyAtom_align to 0x60
  have hasm := invNttLayer2VecPair_eq_asm
    (PolyVec128 dot ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 dot ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (127 - 4 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len2 hdot hiter; dsimp only at hpv
  simp only [hw1, tbl_zetaAtom_layer2 hiter]
  rw [inv_step32_16b iter, inv_sub8a iter hiter]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, inv_neg16 iter hiter, ← inv_addr16 uBase iter]
  refine apply_hback_regs
    ((RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2720Atom pl) ∗
      loopPairInv uBase .full dot (neonInvNttStage16 2 127 true dot).1 (iter + 1) ∗ R)
    hback ?_ ?_
  · have hdropZ := (AtomSep.extract_pers_eq (zetaAtom_ptsToU64 pl hiter)).symm
    have hdropC := (AtomSep.extract_pers_eq (cst16_off2720_ptsToU128 pl)).symm
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc, ← hdropZ, ← hdropC]
    sep_perm
  · refine AtomSep.ObjLink.step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x6c28)
      (inst := .bCond .NE (-104#64))
      AtomSep.Entails.rfl (by decide) (kyberEncapsNeonAtom_bytes_len ▸ by decide)
      enc_rel6c28 (by decide) (by rw [enc_w6c28]; rfl) rfl ?_
    dsimp only [AtomSep.evalPureInstr?]
    rw [inv_ne_120_eq hiter]
    by_cases h15 : iter + 1 < 16
    · simp only [h15, decide_true, ↓reduceIte] at hstep ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c28#64) + (-104#64) =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6bc0#64 by rw [BitVec.add_assoc]; rfl]
      exact hstep _ (by simp [InvEncUL2RegsPreserved]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    · simp only [h15, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c28#64) + 4#64 =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6c2c#64 by rw [BitVec.add_assoc]; rfl]
      exact hstep _ (by simp [InvEncUL2RegsPreserved]) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

@[expose] def encUL4LdrAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4007 (lit_slice_bytes% kyberEncapsNeonAtom 0x6c38 0x4)
theorem encUL4LdrAtom_len : encUL4LdrAtom.bytes.length = 0x4 := by decide +kernel
theorem encUL4LdrAtom_norel : encUL4LdrAtom.relocs = [] := rfl
theorem encUL4LdrAtom_align : Nat.max encUL4LdrAtom.align 4 % 4 = 0 := rfl

@[expose] def encUL4BodyAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4003 (lit_slice_bytes% kyberEncapsNeonAtom 0x6c40 0x50)
theorem encUL4BodyAtom_len : encUL4BodyAtom.bytes.length = 0x50 := by decide +kernel
theorem encUL4BodyAtom_norel : encUL4BodyAtom.relocs = [] := rfl
theorem encUL4BodyAtom_align : Nat.max encUL4BodyAtom.align 4 % 4 = 0 := rfl

private theorem enc_w6c3c : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6c3c = 0x3dc00042#32 :=
  encUL_word32_eq
private theorem enc_rel6c3c :
    AtomSep.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6c3c =
      some { offset := 0x6c3c, kind := .ldst128Lo12,
             target := .atom cst16_off2730Atom.id 0, addend := 0 } := by decide +kernel
private theorem enc_w6c90 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x6c90 = 0x54fffd41#32 :=
  encUL_word32_eq
private theorem enc_rel6c90 :
    AtomSep.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs 0x6c90 = none := by decide +kernel

@[expose] def InvEncUL4RegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧
  rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧ rb.x8 = rb0.x8 ∧ rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧
  rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x19 = rb0.x19 ∧
  rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧ rb.sp = rb0.sp ∧
  rb.simd.v0 = rb0.simd.v0 ∧ rb.simd.v7 = rb0.simd.v7 ∧ rb.simd.v8 = rb0.simd.v8 ∧ rb.simd.v9 = rb0.simd.v9 ∧ rb.simd.v10 = rb0.simd.v10 ∧ rb.simd.v11 = rb0.simd.v11 ∧
  rb.simd.v12 = rb0.simd.v12 ∧ rb.simd.v13 = rb0.simd.v13 ∧ rb.simd.v14 = rb0.simd.v14 ∧ rb.simd.v15 = rb0.simd.v15 ∧ rb.simd.v16 = rb0.simd.v16 ∧ rb.simd.v17 = rb0.simd.v17 ∧
  rb.simd.v18 = rb0.simd.v18 ∧ rb.simd.v19 = rb0.simd.v19 ∧ rb.simd.v20 = rb0.simd.v20 ∧ rb.simd.v21 = rb0.simd.v21 ∧ rb.simd.v22 = rb0.simd.v22 ∧ rb.simd.v23 = rb0.simd.v23 ∧
  rb.simd.v24 = rb0.simd.v24 ∧ rb.simd.v25 = rb0.simd.v25 ∧ rb.simd.v26 = rb0.simd.v26 ∧ rb.simd.v27 = rb0.simd.v27 ∧ rb.simd.v28 = rb0.simd.v28 ∧ rb.simd.v29 = rb0.simd.v29 ∧
  rb.simd.v30 = rb0.simd.v30 ∧ rb.simd.v31 = rb0.simd.v31
theorem InvEncUL4RegsPreserved_refl (rb : MachineRegs) : InvEncUL4RegsPreserved rb rb := by simp [InvEncUL4RegsPreserved]
theorem InvEncUL4RegsPreserved_trans {a b c : MachineRegs} (h1 : InvEncUL4RegsPreserved a b) (h2 : InvEncUL4RegsPreserved b c) :
    InvEncUL4RegsPreserved a c := by simp only [InvEncUL4RegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

theorem encUL4_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (uBase : BitVec 64)
    (p1 : Poly16) (hp1 : p1.size = 256) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx2 : rb.x2 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2730Atom.id))
    (hx9 : rb.x9 = uBase + 16#64) (hx15 : rb.x15 = 124#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv16 : rb.simd.v16 = dup8x16 3329#16) (hv18 : rb.simd.v18 = dup8x16 62209#16)
    (hnext : ∀ rb', InvEncUL4RegsPreserved rb rb' →
      rb'.x9 = uBase + 528#64 → rb'.x15 = 60#64 →
      rb'.simd.v2 = 0x01000100010001000302030203020302#128 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
          polyVecSlots uBase .full (neonInvNttStage16 4 63 false p1).1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
        polyVecSlots uBase .full p1 ∗ R) post := by
  rw [← sepConj_assoc (RODataAtomLoaded zetaAtom pl) (RODataAtomLoaded cst16_off2730Atom pl)]
  refine step_invLoop16 InvEncUL4RegsPreserved_refl (fun _ _ _ => InvEncUL4RegsPreserved_trans)
    (PreMem := RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl)
    (Const := fun r => r.x2 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2730Atom.id) ∧
      r.x20 = pl.atomAddr zetaAtom.id ∧
      r.simd.v16 = dup8x16 3329#16 ∧ r.simd.v18 = dup8x16 62209#16)
    (Var := fun i r => r.x9 = uBase + BitVec.ofNat 64 (32 * i + 16) ∧
      r.x15 = BitVec.ofNat 64 (124 - 4 * i))
    (Extra := fun _ r => r.simd.v2 = 0x01000100010001000302030203020302#128)
    (fun _ _ hp hc => by simp only [InvEncUL4RegsPreserved] at hp; simp [hp, hc])
    (fun iter hiter rb ⟨hx2, hx20, hv16, hv18⟩ ⟨hx9, hx15⟩ hstep => ?_)
    ⟨hx2, hx20, hv16, hv18⟩ ⟨hx9, hx15⟩
    (fun rb' hp ⟨hx9', hx15'⟩ hv2' => by
      rw [sepConj_assoc (RODataAtomLoaded zetaAtom pl)]; exact hnext rb' hp hx9' hx15' hv2')
  rw [sepConj_assoc (RODataAtomLoaded zetaAtom pl)]
  dsimp only [loopPairInv]
  rw [polyPairRange_uncons hiter, inv_addr16 uBase iter, ← inv_neg16 iter hiter,
      AtomSep.extract_pers_eq (zetaAtom_ptsToU32 pl hiter),
      AtomSep.extract_pers_eq (cst16_off2730_ptsToU128 pl)]
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  cases sv
  dsimp only at hx2 hx9 hx15 hx20 hv16 hv18 ⊢
  subst hx2; subst hx9; subst hx15; subst hx20; subst hv16; subst hv18
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL4LdrAtom.bytes)
    (idx := 4007) (start := 0x6c38) (len := 0x4) (endOff := 0x6c3c)
    (hbs := encUL_slice_eq) (hcps := fun plCode0 hback0 => ?_)
  have hldr0 : subAtom 4007 encUL4LdrAtom.bytes = encUL4LdrAtom := rfl
  rw [hldr0] at hback0 ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode0.atomAddr encUL4LdrAtom.id)).symm]
  sym_inv_seg encUL4LdrAtom encUL4LdrAtom_len encUL4LdrAtom_norel encUL4LdrAtom_align to 0x4
  refine apply_hback_regs
    (ptsToU128 (pl.atomAddr cst16_off2730Atom.id) .discarded
        0x01000100010001000302030203020302#128 ∗
      ptsToU32 (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * iter)) .discarded
        (word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)) ∗
      RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl ∗
      polyPairRange uBase .full (neonInvNttStage16 4 63 false p1).1 0 iter ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600)) .full
        (PolyVec128 p1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (uBase + BitVec.ofNat 64 (32 * iter + 16 + 18446744073709551600) + 16#64) .full
        (PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      polyPairRange uBase .full p1 (iter + 1) (15 - iter) ∗ R)
    hback0 (by sep_perm) ?_
  dsimp only [ptsToU128]
  refine AtomSep.step_atom_ldstLo12_memRead (atom := kyberEncapsNeonAtom) (pl := pl)
    (off := 0x6c3c) (scale := 4) (width := 16)
    (inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 2#5) (pl.atomAddr cst16_off2730Atom.id &&& 0xfff#64)))
    AtomSep.Entails.rfl enc_rel6c3c rfl (by decide)
    (by rw [enc_w6c3c]; dsimp only; simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget_zero,
          AtomSep.ObjLink.LinkPlacement.targetBase_atom_zero]; rfl) rfl ?_ (by decide) rfl ?_
  · exact congrArg (fun a => some (a, 16))
      (AtomSep.Pure.pageOf_add_lo12Of (pl.atomAddr cst16_off2730Atom.id))
  change Reaches onExit _ (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn _ ∗
    ptsToU128 (pl.atomAddr cst16_off2730Atom.id) .discarded
      0x01000100010001000302030203020302#128 ∗ _) post
  rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c3c#64) + 4#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x6c40#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_cps_subslice_noRelocs kyberEncapsNeonAtom_bytes_len (bs := encUL4BodyAtom.bytes)
    (idx := 4003) (start := 0x6c40) (len := 0x50) (endOff := 0x6c90)
    (hbs := encUL_slice_eq) (hcps := fun plCode hback => ?_)
  have hbody : subAtom 4003 encUL4BodyAtom.bytes = encUL4BodyAtom := rfl
  rw [hbody] at hback ⊢
  rw [sepConj_assoc (regsOwn _), (BitVec.add_zero (plCode.atomAddr encUL4BodyAtom.id)).symm]
  sym_inv_seg encUL4BodyAtom encUL4BodyAtom_len encUL4BodyAtom_norel encUL4BodyAtom_align to 0x50
  have hasm := invNttLayer4VecPair_eq_asm
    (PolyVec128 p1 ⟨2 * iter % 32, Nat.mod_lt _ (by decide)⟩)
    (PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) (63 - 2 * iter)
  have hfst := congrArg Prod.fst hasm; have hsnd := congrArg Prod.snd hasm
  dsimp only at hfst hsnd
  have hpv := polyVec128_neonInvNttStage16_len4 hp1 hiter; dsimp only at hpv
  simp only [tbl_zetaAtom_layer4 hiter]
  rw [inv_step32_16b iter, inv_sub4a iter hiter]
  rw [hfst, hsnd, ← hpv.1, ← hpv.2, inv_neg16 iter hiter, ← inv_addr16 uBase iter]
  refine apply_hback_regs
    ((RODataAtomLoaded zetaAtom pl ∗ RODataAtomLoaded cst16_off2730Atom pl) ∗
      loopPairInv uBase .full p1 (neonInvNttStage16 4 63 false p1).1 (iter + 1) ∗ R)
    hback ?_ ?_
  · have hdropZ := (AtomSep.extract_pers_eq (zetaAtom_ptsToU32 pl hiter)).symm
    have hdropC := (AtomSep.extract_pers_eq (cst16_off2730_ptsToU128 pl)).symm
    dsimp only [loopPairInv]
    rw [show 16 - (iter + 1) = 15 - iter by omega, ← polyPairRange_snoc, ← hdropZ, ← hdropC]
    sep_perm
  · refine AtomSep.ObjLink.step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x6c90)
      (inst := .bCond .NE (-88#64))
      AtomSep.Entails.rfl (by decide) (kyberEncapsNeonAtom_bytes_len ▸ by decide)
      enc_rel6c90 (by decide) (by rw [enc_w6c90]; rfl) rfl ?_
    dsimp only [AtomSep.evalPureInstr?]
    rw [inv_ne_60_eq hiter]
    by_cases h15 : iter + 1 < 16
    · simp only [h15, decide_true, ↓reduceIte] at hstep ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c90#64) + (-88#64) =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6c38#64 by rw [BitVec.add_assoc]; rfl]
      exact hstep _ (by simp [InvEncUL4RegsPreserved]) ⟨rfl, rfl⟩ rfl
    · simp only [h15, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x6c90#64) + 4#64 =
          pl.atomAddr kyberEncapsNeonAtom.id + 0x6c94#64 by rw [BitVec.add_assoc]; rfl]
      exact hstep _ (by simp [InvEncUL4RegsPreserved]) ⟨rfl, rfl⟩ rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLoops
