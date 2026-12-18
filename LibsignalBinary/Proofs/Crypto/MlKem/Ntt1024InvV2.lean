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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0

/-!
# Kyber-1024 `decapsulate` Decrypt `s^T u` Unrolled `InvNTT` (`len = 8..128 + Barrett`) (`Ntt1024InvV2`)

Proves the 823-instruction relocation-free unrolled `invert_ntt_montgomery` slice
(`kyberDecapsNeonAtom +0x2b20..+0x37fc`, `subAtom 4223..4225`) via
3-segment stage-folded symbolic execution for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches MachineRegs regsOwn ptsToU128 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len subAtom uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 vec32Slots polyVecSlots_eq_vec32Slots
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invUnrolledVec32 invUnrolledVec32_ofPoly_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine (
  reaches_cps_subslice_inline reaches_bupd_body
)

/-- GPRs preserved across `kyberDecapsNeonAtom +0x1f98..+0x37fc`. -/
@[expose] def Dec1VUnrolledRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧
  rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧
  rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x20 = rb0.x20 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧
  rb.sp = rb0.sp

theorem Dec1VUnrolledRegsPreserved_refl (rb : MachineRegs) : Dec1VUnrolledRegsPreserved rb rb := by
  simp [Dec1VUnrolledRegsPreserved]

theorem Dec1VUnrolledRegsPreserved_trans {a b c : MachineRegs}
    (h1 : Dec1VUnrolledRegsPreserved a b) (h2 : Dec1VUnrolledRegsPreserved b c) : Dec1VUnrolledRegsPreserved a c := by
  simp only [Dec1VUnrolledRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

private def dec1VAllAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4220 (lit_slice_bytes% kyberDecapsNeonAtom 0x1f98 0x1864)
private theorem dec1VAllAtom_len : dec1VAllAtom.bytes.length = 0x1864 := by decide +kernel
private theorem dec1VAllAtom_norel : dec1VAllAtom.relocs = [] := rfl
private theorem dec1VAllAtom_align : Nat.max dec1VAllAtom.align 4 % 4 = 0 := rfl

set_option maxHeartbeats 1600000 in
/-- Full 1561-instruction unrolled `InvNTT` (`len = 8..128 + Barrett`) specification
    at `kyberDecapsNeonAtom +0x1f98..+0x37fc` on arbitrary `s0 : Vec32`. -/
theorem dec1VUnrolledVec32_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (s0 : Vec32) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x38e0#64 →
      rb'.x1 = rb.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x38e0#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x37fc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          vec32Slots (rb.sp + 0x6f50#64) .full (invUnrolledVec32 s0) ∗
          ptsToU128 (rb.sp + 0x90#64) .full rb.simd.v7 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x9a0 16 4 ∗ ptsToU128 (rb.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9f0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        vec32Slots (rb.sp + 0x6f50#64) .full s0 ∗
        ptsToUninit (rb.sp + 0x90#64) 16 ∗ uninitSlots rb.sp 0x990 16 7 ∗ R) post := by
  generalize hs1 : stage8Vec32 s0 = s1
  generalize hs2 : stage16Vec32 s1 = s2
  generalize hs3 : stage32Vec32 s2 = s3
  generalize hs4 : stage64Vec32 s3 = s4
  generalize hs5 : stage128Vec32 s4 = s5
  generalize hs6 : barrettVec32 s5 = s6
  have hs6_eq : invUnrolledVec32 s0 = s6 := by
    dsimp only [invUnrolledVec32, Ntt1024InvUnrolledSpec.invUnrolledPartAVec32, Ntt1024InvUnrolledSpec.invUnrolledPartBVec32]; rw [hs1, hs2, hs3, hs4, hs5, hs6]
  dsimp only [vec32Slots, uninitSlots]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, AtomSep.sepConj_emp]
  mlkem_inv_unpack_rb rb
  refine reaches_cps_subslice_inline kyberDecapsNeonAtom_bytes_len (sub := dec1VAllAtom)
    (start := 0x1f98) (len := 0x1864) (endOff := 0x37fc)
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun _plAll _hbackAll => ?_)
  mlkem_bal_mem
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x410
  mlkem_gen_dead [x0, x1, x2, x19, v7, v10, v12, v14, v30, v31]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x7ec
  mlkem_gen_dead [x0, x1, x2, x19, v5, v9, v11, v12, v14, v27, v31]
  simp_inv_auto
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0xb88
  mlkem_gen_dead [v1, v8, v10, v13, v14, v26, v30]
  simp_inv_auto
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x1024
  mlkem_gen_dead [v4, v5, v8, v9, v10, v11, v12, v13, v14, v17, v20, v28]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x1430
  mlkem_gen_dead [v5, v8, v9, v10, v11, v12, v13, v14, v26, v27, v28]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast dec1VAllAtom dec1VAllAtom_len dec1VAllAtom_norel dec1VAllAtom_align hsp to 0x1864
  mlkem_gen_dead [x8, x9, allV]
  simp_inv_auto
  mlkem_clear_inv_lets
  mlkem_exit_cps _hbackAll _plAll
  refine reaches_bupd_body ?_ (hnext _ (by simp [Dec1VUnrolledRegsPreserved]) rfl rfl rfl rfl)
  rw [hs6_eq]
  dsimp only [vec32Slots, uninitSlots]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, AtomSep.sepConj_emp]
  mlkem_bupd_perm

/-- `Poly16` bridge for `kyberDecapsNeonAtom +0x1f98..+0x37fc` taking the
    `len = 2, 4` output polynomial and producing `neonInvNttMontgomery16 dot`. -/
theorem dec1VUnrolled_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dot : Poly16) (hdot : dot.size = 256)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', Dec1VUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x38e0#64 →
      rb'.x1 = rb.sp + 0x6f50#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x38e0#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x37fc#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots (rb.sp + 0x6f50#64) .full (neonInvNttMontgomery16 dot) ∗
          ptsToU128 (rb.sp + 0x90#64) .full rb.simd.v7 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x9a0 16 4 ∗ ptsToU128 (rb.sp + 0x9e0#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9f0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1f98#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots (rb.sp + 0x6f50#64) .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        ptsToUninit (rb.sp + 0x90#64) 16 ∗ uninitSlots rb.sp 0x990 16 7 ∗ R) post := by
  rw [polyVecSlots_eq_vec32Slots (rb.sp + 0x6f50#64) .full]
  refine dec1VUnrolledVec32_spec onExit pl (Vec32.ofPoly (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) rb R post hsp
    (fun rb' hpres hx6_0 hx6_1 hx6_2 hx6_19  => ?_)
  rw [invUnrolledVec32_ofPoly_eq hdot, ← polyVecSlots_eq_vec32Slots (rb.sp + 0x6f50#64) .full]
  exact hnext rb' hpres hx6_0 hx6_1 hx6_2 hx6_19

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV2
