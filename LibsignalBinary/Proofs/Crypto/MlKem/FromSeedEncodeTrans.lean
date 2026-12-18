/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
import ProofLib.Process.FastElfRelocCore

/-!
# Track D Matrix Transpose & `tHat` Serialization (`FromSeedEncodeTrans`)

Proves `+0x6a6c .. +0x6f10` of `generateKeypairAtom`:
1. `9 × 512`-B `A -> A^T` transpose staging + `0x1200`-B copy + `0x320`-B `memset` (`+0x6a6c .. +0x6b5c`),
2. `3 × serialize_12` on `tHat[0..2]` assembling `pk2` (`1,152` B) at `[sp + 0x2730 .. sp + 0x2bb0)` (`+0x6b5c .. +0x6f10`)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans

open Arm64 (leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp MachineRegs StackBelow Entails Reaches regsOwn ptsTo ptsTo_append
  ptsToUninit ptsToUninit_add sepConj_mono_left sepConj_mono_right bupd_frame_r bupd_trans
)
open AtomSep.ObjLink (CodeAtom LinkPlacement RelocSite CodeAtomLoaded relocSiteAt)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
  vecSlotsFrom uninitSlots16 ptsToUninit_eq_uninitSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (
  add_aligned16_mod16 orr_0xc_eq_add polyAdd_getD_lt_mlkemQ
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  kpHeaderSep aMat9Sep polyVec3Sep polyVec3Sep_to_uninit Vec3Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer (
  CalleeKeep tHat0SubAtom tHat1SubAtom tHat2SubAtom
  step_tHat0_loop step_tHat1_loop step_tHat2_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (
  bv64_add_eq sp_off_len_bound bytes32_exists_pair
  vecSlotsFrom_zero24_eq reaches_bupd_at reaches_forget_at
  reaches_enter_kp_subAtom reaches_exit_kp_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep (kpSubStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts keccakSlicePairBytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd byteEncode vecDotNtt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

/-! ## 1. Lean v4.35.0 `rfl`-Default Call Combinators (`step_kp_memcpy_uninit`, `step_kp_memset_uninit`, `step_kp_keccak2_06_single`) -/

set_option linter.unusedSimpArgs false in
theorem step_kp_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {dst src : BitVec 64} {len : Nat}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl))
    (hx0 : rb.x0 = dst := by
      simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl)
    (hx1 : rb.x1 = src := by
      simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl)
    (hx2 : rb.x2.toNat = len := by rfl)
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r := by rfl)
    (htgt : r.target = .sym "memcpy" false := by rfl)
    (hkind : r.kind = .call26 := by rfl)
    (hadd : r.addend = 0 := by rfl)
    (hw : word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel)
    (hnext : off + 4 = nextOff := by rfl)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) post :=
  FromSeedEncodeCall.step_kp_memcpy_uninit hpl dq srcBs hven hsp16 hlen hdst_bnd hsrc_bnd
    hkeep hx0 hx1 hx2 hrel htgt hkind hadd hw hnext hcont hperm

set_option linter.unusedSimpArgs false in
theorem step_kp_memset_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {dst : BitVec 64} {len : Nat}
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl))
    (hx0 : rb.x0 = dst := by
      simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl)
    (hx1 : rb.x1.truncate 8 = 0#8 := by rfl)
    (hx2 : rb.x2.toNat = len := by rfl)
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r := by rfl)
    (htgt : r.target = .sym "memset" false := by rfl)
    (hkind : r.kind = .call26 := by rfl)
    (hadd : r.addend = 0 := by rfl)
    (hw : word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel)
    (hnext : off + 4 = nextOff := by rfl)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗ ptsToUninit dst len ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) post :=
  FromSeedEncodeCall.step_kp_memset_uninit hpl hven hsp16 hdst_bnd
    hkeep hx0 hx1 hx2 hrel htgt hkind hadd hw hnext hcont hperm

set_option linter.unusedSimpArgs false in
theorem step_kp_keccak2_06_single {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hk : KeccakNeonContracts pl) {descPtr msgPtr out1 out2 : BitVec 64}
    (dqDesc dqMsg : Dfrac) (msg : List (BitVec 8))
    {off nextOff : Nat} {r : RelocSite}
    {sp x19v x20v x21v x22v : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt generateKeypairAtom.id off = none)
    (hsp16 : sp.toNat % 16 = 0)
    (hcap : 1040 ≤ cap)
    (hlen_lt : msg.length < 2 ^ 32)
    (hmsg_bnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl))
    (hx0 : rb.x0 = descPtr := by
      simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl)
    (hx1 : rb.x1 = out1 := by
      simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] <;> rfl)
    (hx2 : rb.x2 = out2 := by
      simp +zetaDelta (config := { failIfUnchanged := false }) only [bv64_add_eq, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;> rfl)
    (hrel : relocSiteAt generateKeypairAtom.relocs off = some r := by rfl)
    (htgt : r.target = .atom keccak2_136_06Atom.id 0 := by rfl)
    (hkind : r.kind = .call26 := by rfl)
    (hadd : r.addend = 0 := by rfl)
    (hw : word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel)
    (hnext : off + 4 = nextOff := by rfl)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 nextOff)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
         ptsTo msgPtr dqMsg msg ∗
         ptsTo out1 .full (sha3_256List msg) ∗
         ptsTo out2 .full (sha3_256List msg) ∗ Q) post)
    (hperm : P ⊢ StackBelow sp cap ∗
        ptsTo descPtr dqDesc (keccakSlicePairBytes msgPtr msg.length msgPtr msg.length) ∗
        ptsTo msgPtr dqMsg msg ∗
        ptsToUninit out1 32 ∗ ptsToUninit out2 32 ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ P) post :=
  FromSeedEncodeCall.step_kp_keccak2_06_single hk dqDesc dqMsg msg hven hsp16 hcap hlen_lt hmsg_bnd
    hkeep hx0 hx1 hx2 hrel htgt hkind hadd hw hnext hcont hperm

/-! ## 2. Matrix Transpose Staging & Copy (`+0x6a6c .. +0x6b5c`) -/

theorem with_kp_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := h

@[expose] def pkTransInitBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6a6c 0x34

@[expose] def pkTransInitSubAtom : CodeAtom := subAtom 4500 pkTransInitBytes

private theorem aMat9Sep_to_uninit (sp : BitVec 64) (aMat16 : Fin 3 → Fin 3 → Poly16) :
    aMat9Sep sp .full aMat16 ⊢ |==> ptsToUninit (sp + 0x0ed0#64) 0x1200 := by
  let r0 : Fin 3 → Poly16 := fun j => aMat16 0 j
  let r1 : Fin 3 → Poly16 := fun j => aMat16 1 j
  let r2 : Fin 3 → Poly16 := fun j => aMat16 2 j
  have heq : aMat9Sep sp .full aMat16 =
      (polyVec3Sep (sp + 0x0ed0#64) .full r0 ∗ polyVec3Sep (sp + 0x14d0#64) .full r1 ∗
       polyVec3Sep (sp + 0x1ad0#64) .full r2) := by
    unfold aMat9Sep polyVec3Sep; dsimp only [r0, r1, r2]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  rw [heq]
  have hs0 : (polyVec3Sep (sp + 0x0ed0#64) .full r0 ∗ polyVec3Sep (sp + 0x14d0#64) .full r1 ∗
      polyVec3Sep (sp + 0x1ad0#64) .full r2) ⊢
      |==> (ptsToUninit (sp + 0x0ed0#64) 0x0600 ∗ polyVec3Sep (sp + 0x14d0#64) .full r1 ∗
      polyVec3Sep (sp + 0x1ad0#64) .full r2) :=
    Entails.trans (sepConj_mono_left _ (polyVec3Sep_to_uninit (sp + 0x0ed0#64) r0)) (bupd_frame_r _ _)
  have hs1 : (ptsToUninit (sp + 0x0ed0#64) 0x0600 ∗ polyVec3Sep (sp + 0x14d0#64) .full r1 ∗
      polyVec3Sep (sp + 0x1ad0#64) .full r2) ⊢
      |==> (ptsToUninit (sp + 0x0ed0#64) 0x0600 ∗ ptsToUninit (sp + 0x14d0#64) 0x0600 ∗
      polyVec3Sep (sp + 0x1ad0#64) .full r2) :=
    Entails.trans
      (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ (polyVec3Sep_to_uninit (sp + 0x14d0#64) r1)) (bupd_frame_r _ _)))
      (AtomSep.bupd_frame_l _ _)
  have hs2 : (ptsToUninit (sp + 0x0ed0#64) 0x0600 ∗ ptsToUninit (sp + 0x14d0#64) 0x0600 ∗
      polyVec3Sep (sp + 0x1ad0#64) .full r2) ⊢
      |==> (ptsToUninit (sp + 0x0ed0#64) 0x0600 ∗ ptsToUninit (sp + 0x14d0#64) 0x0600 ∗
      ptsToUninit (sp + 0x1ad0#64) 0x0600) :=
    Entails.trans
      (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (polyVec3Sep_to_uninit (sp + 0x1ad0#64) r2)) (AtomSep.bupd_frame_l _ _)))
      (AtomSep.bupd_frame_l _ _)
  have hmerge : (ptsToUninit (sp + 0x0ed0#64) 0x0600 ∗ ptsToUninit (sp + 0x14d0#64) 0x0600 ∗
      ptsToUninit (sp + 0x1ad0#64) 0x0600) = ptsToUninit (sp + 0x0ed0#64) 0x1200 := by
    rw [show (0x1200 : Nat) = 0x0600 + (0x0600 + 0x0600) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hmerge]
  have h01 := Entails.trans hs0 (AtomSep.bupd_mono hs1); rw [bupd_trans] at h01
  have h012 := Entails.trans h01 (AtomSep.bupd_mono hs2); rw [bupd_trans] at h012
  exact h012

private theorem merge_9x512 (base : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 : List (BitVec 8))
    (h0 : b0.length = 512) (h1 : b1.length = 512) (h2 : b2.length = 512)
    (h3 : b3.length = 512) (h4 : b4.length = 512) (h5 : b5.length = 512)
    (h6 : b6.length = 512) (h7 : b7.length = 512) (h8 : b8.length = 512) :
    (ptsTo base .full b0 ∗ ptsTo (base + 0x200#64) .full b1 ∗
     ptsTo (base + 0x400#64) .full b2 ∗ ptsTo (base + 0x600#64) .full b3 ∗
     ptsTo (base + 0x800#64) .full b4 ∗ ptsTo (base + 0xa00#64) .full b5 ∗
     ptsTo (base + 0xc00#64) .full b6 ∗ ptsTo (base + 0xe00#64) .full b7 ∗
     ptsTo (base + 0x1000#64) .full b8) =
    ptsTo base .full (b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ (b7 ++ b8)))))))) := by
  repeat rw [ptsTo_append (by simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8]; decide)]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, BitVec.add_assoc, BitVec.reduceAdd]

private theorem merge_3x384 (base : BitVec 64) (b0 b1 b2 : List (BitVec 8))
    (h0 : b0.length = 384) (h1 : b1.length = 384) (h2 : b2.length = 384) :
    (ptsTo base .full b0 ∗ ptsTo (base + 0x180#64) .full b1 ∗
     ptsTo (base + 0x300#64) .full b2) = ptsTo base .full (b0 ++ (b1 ++ b2)) := by
  rw [ptsTo_append (by simp only [List.length_append, h0, h1, h2]; decide),
      ptsTo_append (by simp only [h1, h2]; decide)]
  simp only [h0, h1, BitVec.add_assoc, BitVec.reduceAdd]

attribute [local irreducible] byteEncode poly32Bytes PolyVec128 FromSeedLoadedCtx

private def transRegionBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6a6c 0x4a4

private theorem transRegionBytes_eq :
    transRegionBytes = (generateKeypairAtom.bytes.drop 0x6a6c).take 0x4a4 := by
  rw [← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]
  exact FastElfCore.fastBytesEq_sound rfl

private theorem trans_subBytes_eq {bs : List (BitVec 8)} (start rel len : Nat)
    (hstart : start = 0x6a6c + rel := by rfl)
    (hbnd : rel + len ≤ 0x4a4 := by decide)
    (h : FastElfCore.fastBytesEq bs
      (FastElfCore.fastTake len (FastElfCore.fastDropBytes rel transRegionBytes)) = true := by rfl) :
    bs = (generateKeypairAtom.bytes.drop start).take len := by
  subst hstart
  have hbs : bs = (transRegionBytes.drop rel).take len := by
    rw [← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]
    exact FastElfCore.fastBytesEq_sound h
  rw [hbs, transRegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem trans_bl_word_ok (off rel : Nat)
    (hoff : off = 0x6a6c + rel := by rfl)
    (hbnd : rel + 4 ≤ 0x4a4 := by decide)
    (h : word32OfBytesLE (FastElfCore.fastDropBytes rel transRegionBytes) 0 &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  subst hoff
  rw [← AtomSep.ObjLink.word32OfBytesLE_drop_take generateKeypairAtom.bytes hbnd,
      ← transRegionBytes_eq, AtomSep.ObjLink.word32OfBytesLE_eq_drop_zero,
      ← FastElfCore.fastDropBytes_eq_drop]
  exact h

private theorem step_pk_transpose_0_5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    {sp seedPtr outPtr : BitVec 64} {cap : Nat} {rho : List (BitVec 8)}
    {aMat16 : Fin 3 → Fin 3 → Poly16} {rb : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hrho_len : rho.length = 32)
    (hrb_sp : rb.sp = sp) (hrb_fp : rb.x29 = sp + 0x7550#64)
    (hcont : ∀ rb5 : MachineRegs,
      CalleeKeep sp (sp + 0x20d0#64) (sp + 0x08d0#64) (sp + 0x4410#64) (sp + 0x0ed0#64) rb5 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6ae8#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb5 ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
         aMat9Sep sp .full aMat16 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
         ptsToUninit (sp + 0x28b0#64) 0x320 ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (aMat16 0 0))) ∗
         ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (aMat16 1 0))) ∗
         ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (aMat16 2 0))) ∗
         ptsTo (sp + 0x4a10#64) .full (poly32Bytes (PolyVec128 (aMat16 0 1))) ∗
         ptsTo (sp + 0x4c10#64) .full (poly32Bytes (PolyVec128 (aMat16 1 1))) ∗
         ptsToUninit (sp + 0x4e10#64) 512 ∗ ptsToUninit (sp + 0x5010#64) 512 ∗
         ptsToUninit (sp + 0x5210#64) 512 ∗ ptsToUninit (sp + 0x5410#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6a6c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗
       StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
       aMat9Sep sp .full aMat16 ∗ ptsToUninit (sp + 0x20d0#64) 0x20 ∗
       ptsToUninit (sp + 0x28b0#64) 0x320 ∗ ptsToUninit (sp + 0x4410#64) 0x1200 ∗ R) post := by
  rcases bytes32_exists_pair hrho_len with ⟨vr0, vr1, hrho_eq⟩
  have hsplit_hdr : kpHeaderSep sp seedPtr outPtr rho =
      (ptsTo sp .full (leBytes128 vr0) ∗ ptsTo (sp + 0x10#64) .full (leBytes128 vr1) ∗
       ptsToUninit (sp + 0x0020#64) 8 ∗ ptsTo (sp + 0x0028#64) .full (leBytes64 seedPtr) ∗
       ptsTo (sp + 0x0030#64) .full (leBytes64 outPtr) ∗
       ptsTo (sp + 0x0038#64) .full (leBytes64 (sp + 0x0ed0#64))) := by
    unfold kpHeaderSep
    rw [hrho_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    sep_perm
  have hsplit_rho_dst : ptsToUninit (sp + 0x20d0#64) 0x20 =
      (ptsToUninit (sp + 0x20d0#64) 16 ∗ ptsToUninit (sp + 0x20e0#64) 16) := by
    rw [show (0x20 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit_hdr, hsplit_rho_dst]
  refine reaches_enter_kp_subAtom (start := 0x6a6c) (len := 0x34) pkTransInitSubAtom rfl
    (trans_subBytes_eq 0x6a6c 0x0 0x34) ?_
  intro pl' hlink
  cases rb; rename_i simd; cases simd
  dsimp only at hrb_sp hrb_fp ⊢
  cases hrb_sp.symm; subst hrb_fp
  kp_sub_steps to 0x34
  have hmerge_rho_dst :
      (ptsTo (sp + 0x20d0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x20e0#64) .full (leBytes128 vr1)) = ptsTo (sp + 0x20d0#64) .full rho := by
    rw [hrho_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom pkTransInitSubAtom rfl hlink (endOff := 0x6aa0)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
      aMat9Sep sp .full aMat16 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
      ptsToUninit (sp + 0x28b0#64) 0x320 ∗ ptsToUninit (sp + 0x4410#64) 0x1200 ∗ R) rfl ?_ ?_
  swap
  · rw [hsplit_hdr, ← hmerge_rho_dst]; sep_frame
  unfold aMat9Sep
  have hsplit_4410 : ptsToUninit (sp + 0x4410#64) 0x1200 =
      (ptsToUninit (sp + 0x4410#64) 512 ∗ ptsToUninit (sp + 0x4610#64) 512 ∗
       ptsToUninit (sp + 0x4810#64) 512 ∗ ptsToUninit (sp + 0x4a10#64) 512 ∗
       ptsToUninit (sp + 0x4c10#64) 512 ∗ ptsToUninit (sp + 0x4e10#64) 512 ∗
       ptsToUninit (sp + 0x5010#64) 512 ∗ ptsToUninit (sp + 0x5210#64) 512 ∗
       ptsToUninit (sp + 0x5410#64) 512) := by
    rw [show (0x1200 : Nat) =
      512 + (512 + (512 + (512 + (512 + (512 + (512 + (512 + 512))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit_4410]
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 0 0)))
    (dst := sp + 0x4410#64) (src := sp + 0x0ed0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6aa0 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x4410 512) (sp_off_len_bound hsp_bnd 0x0ed0 512)
    (hw := trans_bl_word_ok 0x6aa0 0x34) (hcont := fun rb1 hk1 => ?_)
  rcases hk1 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb1; rename_i simd1; cases simd1
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 3
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 1 0)))
    (dst := sp + 0x4610#64) (src := sp + 0x14d0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6ab0 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x4610 512) (sp_off_len_bound hsp_bnd 0x14d0 512)
    (hw := trans_bl_word_ok 0x6ab0 0x44) (hcont := fun rb2 hk2 => ?_)
  rcases hk2 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb2; rename_i simd2; cases simd2
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 2 0)))
    (dst := sp + 0x4810#64) (src := sp + 0x1ad0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6ac4 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x4810 512) (sp_off_len_bound hsp_bnd 0x1ad0 512)
    (hw := trans_bl_word_ok 0x6ac4 0x58) (hcont := fun rb3 hk3 => ?_)
  rcases hk3 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb3; rename_i simd3; cases simd3
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 3
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 0 1)))
    (dst := sp + 0x4a10#64) (src := sp + 0x10d0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6ad4 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x4a10 512) (sp_off_len_bound hsp_bnd 0x10d0 512)
    (hw := trans_bl_word_ok 0x6ad4 0x68) (hcont := fun rb4 hk4 => ?_)
  rcases hk4 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb4; rename_i simd4; cases simd4
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 3
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 1 1)))
    (dst := sp + 0x4c10#64) (src := sp + 0x16d0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6ae4 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x4c10 512) (sp_off_len_bound hsp_bnd 0x16d0 512)
    (hw := trans_bl_word_ok 0x6ae4 0x78) (hcont := fun rb5 hk5 => ?_)
  refine Reaches.mono_pre (by unfold aMat9Sep; sep_frame) (hcont rb5 hk5)

theorem step_pk_transpose {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    {sp seedPtr outPtr : BitVec 64} {cap : Nat} {rho : List (BitVec 8)}
    {aMat16 : Fin 3 → Fin 3 → Poly16} {rb : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hrho_len : rho.length = 32)
    (hrb_sp : rb.sp = sp) (hrb_fp : rb.x29 = sp + 0x7550#64)
    (hcont : ∀ (rb' : MachineRegs) (aTransBs : List (BitVec 8)),
      CalleeKeep sp (sp + 0x20d0#64) (sp + 0x08d0#64) (sp + 0x4410#64) (sp + 0x0ed0#64) rb' →
      aTransBs.length = 0x1200 →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6b5c#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
         ptsTo (sp + 0x0ed0#64) .full aTransBs ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
         ptsToUninit (sp + 0x28b0#64) 0x320 ∗ ptsToUninit (sp + 0x4410#64) 0x1200 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6a6c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗
       StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
       aMat9Sep sp .full aMat16 ∗ ptsToUninit (sp + 0x20d0#64) 0x20 ∗
       ptsToUninit (sp + 0x28b0#64) 0x320 ∗ ptsToUninit (sp + 0x4410#64) 0x1200 ∗ R) post := by
  refine step_pk_transpose_0_5 hpl hsp16 hsp_bnd hrho_len hrb_sp hrb_fp fun rb5 hk5 => ?_
  unfold aMat9Sep
  rcases hk5 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb5; rename_i simd5; cases simd5
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 2 1)))
    (dst := sp + 0x4e10#64) (src := sp + 0x1cd0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6af8 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x4e10 512) (sp_off_len_bound hsp_bnd 0x1cd0 512)
    (hw := trans_bl_word_ok 0x6af8 0x8c) (hcont := fun rb6 hk6 => ?_)
  rcases hk6 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb6; rename_i simd6; cases simd6
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 3
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 0 2)))
    (dst := sp + 0x5010#64) (src := sp + 0x12d0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6b08 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x5010 512) (sp_off_len_bound hsp_bnd 0x12d0 512)
    (hw := trans_bl_word_ok 0x6b08 0x9c) (hcont := fun rb7 hk7 => ?_)
  rcases hk7 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb7; rename_i simd7; cases simd7
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 3
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 1 2)))
    (dst := sp + 0x5210#64) (src := sp + 0x18d0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6b18 hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x5210 512) (sp_off_len_bound hsp_bnd 0x18d0 512)
    (hw := trans_bl_word_ok 0x6b18 0xac) (hcont := fun rb8 hk8 => ?_)
  rcases hk8 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb8; rename_i simd8; cases simd8
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full (poly32Bytes (PolyVec128 (aMat16 2 2)))
    (dst := sp + 0x5410#64) (src := sp + 0x1ed0#64) (len := 512)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6b2c hsp16 (poly32Bytes_length _)
    (sp_off_len_bound hsp_bnd 0x5410 512) (sp_off_len_bound hsp_bnd 0x1ed0 512)
    (hw := trans_bl_word_ok 0x6b2c 0xc0) (hcont := fun rb9 hk9 => ?_)
  let aTransBs :=
    poly32Bytes (PolyVec128 (aMat16 0 0)) ++ (poly32Bytes (PolyVec128 (aMat16 1 0)) ++
    (poly32Bytes (PolyVec128 (aMat16 2 0)) ++ (poly32Bytes (PolyVec128 (aMat16 0 1)) ++
    (poly32Bytes (PolyVec128 (aMat16 1 1)) ++ (poly32Bytes (PolyVec128 (aMat16 2 1)) ++
    (poly32Bytes (PolyVec128 (aMat16 0 2)) ++ (poly32Bytes (PolyVec128 (aMat16 1 2)) ++
     poly32Bytes (PolyVec128 (aMat16 2 2)))))))))
  have haTrans_len : aTransBs.length = 0x1200 := by simp only [aTransBs, List.length_append, poly32Bytes_length]
  have hm4410 := merge_9x512 (sp + 0x4410#64)
    (poly32Bytes (PolyVec128 (aMat16 0 0))) (poly32Bytes (PolyVec128 (aMat16 1 0))) (poly32Bytes (PolyVec128 (aMat16 2 0)))
    (poly32Bytes (PolyVec128 (aMat16 0 1))) (poly32Bytes (PolyVec128 (aMat16 1 1))) (poly32Bytes (PolyVec128 (aMat16 2 1)))
    (poly32Bytes (PolyVec128 (aMat16 0 2))) (poly32Bytes (PolyVec128 (aMat16 1 2))) (poly32Bytes (PolyVec128 (aMat16 2 2)))
    (poly32Bytes_length _) (poly32Bytes_length _) (poly32Bytes_length _) (poly32Bytes_length _) (poly32Bytes_length _)
    (poly32Bytes_length _) (poly32Bytes_length _) (poly32Bytes_length _) (poly32Bytes_length _)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm4410
  refine reaches_bupd_at (aMat9Sep_to_uninit sp aMat16) ?_ (by unfold aMat9Sep; sep_cancel; exact Entails.refl _)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb9 ∗ FromSeedLoadedCtx pl ∗
      StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
      ptsToUninit (sp + 0x0ed0#64) 0x1200 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
      ptsToUninit (sp + 0x28b0#64) 0x320 ∗ ptsTo (sp + 0x4410#64) .full aTransBs ∗ R)
    (by dsimp only [aTransBs]; rw [← hm4410]; sep_frame) ?_
  rcases hk9 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb9; rename_i simd9; cases simd9
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full aTransBs
    (dst := sp + 0x0ed0#64) (src := sp + 0x4410#64) (len := 0x1200)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6b40 hsp16 haTrans_len
    (sp_off_len_bound hsp_bnd 0x0ed0 0x1200) (sp_off_len_bound hsp_bnd 0x4410 0x1200)
    (hw := trans_bl_word_ok 0x6b40 0xd4) (hcont := fun rb10 hk10 => ?_)
  refine reaches_forget_at haTrans_len (addr := sp + 0x4410#64) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb10 ∗ FromSeedLoadedCtx pl ∗
      StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
      ptsTo (sp + 0x0ed0#64) .full aTransBs ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
      ptsToUninit (sp + 0x28b0#64) 0x320 ∗ ptsToUninit (sp + 0x4410#64) 0x1200 ∗ R) (by sep_frame) ?_
  rcases hk10 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb10; rename_i simd10; cases simd10
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 5
  refine step_kp_memset_uninit hpl (dst := sp + 0x28b0#64) (len := 0x320)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x08d0#64) (x21v := sp + 0x4410#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6b58 hsp16 (sp_off_len_bound hsp_bnd 0x28b0 0x320)
    (hw := trans_bl_word_ok 0x6b58 0xec) (hcont := fun rb11 hk11 => ?_)
  refine reaches_forget_at (bs := List.replicate 0x320 0#8) List.length_replicate (addr := sp + 0x28b0#64) ?_
  exact Reaches.mono_pre (by sep_frame) (hcont rb11 aTransBs hk11 haTrans_len)

/-! ## 3. `3 × serialize_12` on `tHat[0..2]` (`+0x6b5c .. +0x6f10`) -/

@[expose] def pkZero0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6b5c 0x7c
@[expose] def pkZero0SubAtom : CodeAtom := subAtom 4501 pkZero0Bytes

@[expose] def pkZero1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6ca8 0x78
@[expose] def pkZero1SubAtom : CodeAtom := subAtom 4502 pkZero1Bytes

@[expose] def pkZero2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6dec 0x58
@[expose] def pkZero2SubAtom : CodeAtom := subAtom 4503 pkZero2Bytes

theorem range3_map_flatten (f : Nat → List (BitVec 8)) :
    ((List.range 3).map f).flatten = f 0 ++ (f 1 ++ f 2) := by
  rw [show List.range 3 = [0, 1, 2] by decide]; simp

theorem ptsToUninit_384_eq_slots24 (addr : BitVec 64) :
    ptsToUninit addr 0x180 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 0x10#64) 16 ∗ ptsToUninit (addr + 0x20#64) 16 ∗ ptsToUninit (addr + 0x30#64) 16 ∗
       ptsToUninit (addr + 0x40#64) 16 ∗ ptsToUninit (addr + 0x50#64) 16 ∗ ptsToUninit (addr + 0x60#64) 16 ∗ ptsToUninit (addr + 0x70#64) 16 ∗
       ptsToUninit (addr + 0x80#64) 16 ∗ ptsToUninit (addr + 0x90#64) 16 ∗ ptsToUninit (addr + 0xa0#64) 16 ∗ ptsToUninit (addr + 0xb0#64) 16 ∗
       ptsToUninit (addr + 0xc0#64) 16 ∗ ptsToUninit (addr + 0xd0#64) 16 ∗ ptsToUninit (addr + 0xe0#64) 16 ∗ ptsToUninit (addr + 0xf0#64) 16 ∗
       ptsToUninit (addr + 0x100#64) 16 ∗ ptsToUninit (addr + 0x110#64) 16 ∗ ptsToUninit (addr + 0x120#64) 16 ∗ ptsToUninit (addr + 0x130#64) 16 ∗
       ptsToUninit (addr + 0x140#64) 16 ∗ ptsToUninit (addr + 0x150#64) 16 ∗ ptsToUninit (addr + 0x160#64) 16 ∗ ptsToUninit (addr + 0x170#64) 16) := by
  have h0 := ptsToUninit_eq_uninitSlots16 addr 0 24 (by decide)
  simp only [BitVec.add_zero] at h0; rw [h0]
  simp only [uninitSlots16, Nat.reduceAdd, ← BitVec.ofNat_eq_ofNat, AtomSep.sepConj_emp]
  rw [show addr + 0 = addr from BitVec.add_zero addr]

theorem slots24_zero_eq_ptsTo_384 (addr : BitVec 64) :
    (ptsTo addr .full (leBytes128 0#128) ∗ ptsTo (addr + 0x10#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x20#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x30#64) .full (leBytes128 0#128) ∗
     ptsTo (addr + 0x40#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x50#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x60#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x70#64) .full (leBytes128 0#128) ∗
     ptsTo (addr + 0x80#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x90#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0xa0#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0xb0#64) .full (leBytes128 0#128) ∗
     ptsTo (addr + 0xc0#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0xd0#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0xe0#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0xf0#64) .full (leBytes128 0#128) ∗
     ptsTo (addr + 0x100#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x110#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x120#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x130#64) .full (leBytes128 0#128) ∗
     ptsTo (addr + 0x140#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x150#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x160#64) .full (leBytes128 0#128) ∗ ptsTo (addr + 0x170#64) .full (leBytes128 0#128)) =
    ptsTo addr .full (List.replicate 384 0#8) := by
  have hm := vecSlotsFrom_zero24_eq addr 0
  simp only [BitVec.add_zero] at hm; rw [← hm]
  simp only [vecSlotsFrom, Nat.reduceAdd, ← BitVec.ofNat_eq_ofNat, AtomSep.sepConj_emp]
  rw [show addr + 0 = addr from BitVec.add_zero addr]

attribute [local irreducible] List.replicate

private theorem step_pk_ser_tHat_01 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {sp x21v x22v : BitVec 64} {cap : Nat}
    {tHat16 : Fin 3 → Poly16} {tHat : Array Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (htHat : Vec3Represents 1664 tHat16 tHat)
    (hcanon : ∀ (i : Fin 3) (idx : Nat), idx < 256 → (tHat.getD i.val zeroPoly).getD idx 0 < 3329)
    (hkeep : CalleeKeep sp (sp + 0x20d0#64) (sp + 0x08d0#64) x21v x22v rb)
    (hcont : ∀ rbC1b : MachineRegs,
      CalleeKeep sp (sp + 0x20d0#64) (sp + 0x6cf0#64) x21v x22v rbC1b →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6dec#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rbC1b ∗ FromSeedLoadedCtx pl ∗
         StackBelow sp cap ∗
         ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
         ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
         ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
         ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
         ptsTo (sp + 0x28b0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
         ptsToUninit (sp + 0x2a30#64) 0x180 ∗
         ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6b5c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗
       StackBelow sp cap ∗ polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
       ptsToUninit (sp + 0x2730#64) 0x480 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) post := by
  have hor_6cf0 : (sp + 0x6cf0#64) ||| 0xc#64 = (sp + 0x6cf0#64) + 0xc#64 := by
    simpa only [BitVec.ofNat_eq_ofNat] using orr_0xc_eq_add (add_aligned16_mod16 (base := sp) (off := 0x6cf0) hsp16 (by decide))
  have hsplit_2730 : ptsToUninit (sp + 0x2730#64) 0x480 =
      (ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x180 ∗ ptsToUninit (sp + 0x2a30#64) 0x180) := by
    rw [show (0x480 : Nat) = 0x180 + (0x180 + 0x180) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold polyVec3Sep; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [hsplit_2730, ptsToUninit_384_eq_slots24 (sp + 0x6cf0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_kp_subAtom (start := 0x6b5c) (len := 0x7c) pkZero0SubAtom rfl
    (trans_subBytes_eq 0x6b5c 0xf0 0x7c) fun pl0 hlink0 => ?_
  rcases hkeep with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rb; rename_i simd0; cases simd0
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_sub_steps to 0x7c
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd, hor_6cf0]
  refine reaches_exit_kp_subAtom pkZero0SubAtom rfl hlink0 (endOff := 0x6bd8)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x180 ∗
      ptsToUninit (sp + 0x2a30#64) 0x180 ∗
      ptsTo (sp + 0x6cf0#64) .full (List.replicate 384 0#8) ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) rfl ?_ ?_
  swap
  · rw [← slots24_zero_eq_ptsTo_384 (sp + 0x6cf0#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  -- Loop `tHat0` (`+0x6bd8 .. +0x6c70`):
  refine reaches_enter_kp_subAtom (start := 0x6bd8) (len := 0x98) tHat0SubAtom rfl
    (trans_subBytes_eq 0x6bd8 0x16c 0x98) fun plL0 hlinkL0 => ?_
  refine with_kp_regs ?_; intro rbCur0
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_tHat0_loop (pl' := plL0) (sp := sp) (x21v := x21v) (x22v := x22v) (rb0 := rbCur0)
      (src := sp + 0x08d0#64) (dst := sp + 0x6cf0#64)
      (htHat 0).1 (by decide) (htHat 0).2 (hcanon 0)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (by dsimp only [rbCur0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) rfl fun rbL0 hkL0 => ?_)
  refine reaches_exit_kp_subAtom tHat0SubAtom rfl hlinkL0 (endOff := 0x6c70)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x180 ∗
      ptsToUninit (sp + 0x2a30#64) 0x180 ∗
      ptsTo (sp + 0x6cf0#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) rfl ?_ (by sep_frame)
  rcases hkL0 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbL0; rename_i simdL0; cases simdL0
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_steps 7
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 0 zeroPoly))
    (dst := sp + 0x7190#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x6cf0#64) (x21v := x21v) (x22v := x22v)
    hpl.ven_6c8c hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x7190 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := trans_bl_word_ok 0x6c8c 0x220) (hcont := fun rbC0a hkC0a => ?_)
  rcases hkC0a with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbC0a; rename_i simdC0a; cases simdC0a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_steps 5
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 0 zeroPoly))
    (dst := sp + 0x2730#64) (src := sp + 0x7190#64) (len := 384)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x6cf0#64) (x21v := x21v) (x22v := x22v)
    hpl.ven_6ca4 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x2730 384) (sp_off_len_bound hsp_bnd 0x7190 384)
    (hw := trans_bl_word_ok 0x6ca4 0x238) (hcont := fun rbC0b hkC0b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x7190#64) ?_
  -- 2. Preamble 1 (`+0x6ca8 .. +0x6d20`):
  rw [ptsToUninit_384_eq_slots24 (sp + 0x6cf0#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_kp_subAtom (start := 0x6ca8) (len := 0x78) pkZero1SubAtom rfl
      (trans_subBytes_eq 0x6ca8 0x23c 0x78) fun pl1 hlink1 => ?_)
  rcases hkC0b with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbC0b; rename_i simd1; cases simd1
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_sub_steps to 0x78
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd, hor_6cf0]
  refine reaches_exit_kp_subAtom pkZero1SubAtom rfl hlink1 (endOff := 0x6d20)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsToUninit (sp + 0x28b0#64) 0x180 ∗ ptsToUninit (sp + 0x2a30#64) 0x180 ∗
      ptsTo (sp + 0x6cf0#64) .full (List.replicate 384 0#8) ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) rfl ?_ ?_
  swap
  · rw [← slots24_zero_eq_ptsTo_384 (sp + 0x6cf0#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  -- Loop `tHat1` (`+0x6d20 .. +0x6db8`):
  have hx10_1 : sp + 0x08d0#64 = (sp + 0x0ad0#64) - 0x200#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine reaches_enter_kp_subAtom (start := 0x6d20) (len := 0x98) tHat1SubAtom rfl
    (trans_subBytes_eq 0x6d20 0x2b4 0x98) fun plL1 hlinkL1 => ?_
  refine with_kp_regs ?_; intro rbCur1
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_tHat1_loop (pl' := plL1) (sp := sp) (x21v := x21v) (x22v := x22v) (rb0 := rbCur1)
      (src := sp + 0x0ad0#64) (dst := sp + 0x6cf0#64)
      (htHat 1).1 (by decide) (htHat 1).2 (hcanon 1)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hx10_1 rfl (by dsimp only [rbCur1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) rfl fun rbL1 hkL1 => ?_)
  refine reaches_exit_kp_subAtom tHat1SubAtom rfl hlinkL1 (endOff := 0x6db8)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsToUninit (sp + 0x28b0#64) 0x180 ∗ ptsToUninit (sp + 0x2a30#64) 0x180 ∗
      ptsTo (sp + 0x6cf0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) rfl ?_ (by sep_frame)
  rcases hkL1 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbL1; rename_i simdL1; cases simdL1
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_steps 5
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 1 zeroPoly))
    (dst := sp + 0x7190#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x6cf0#64) (x21v := x21v) (x22v := x22v)
    hpl.ven_6dcc hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x7190 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := trans_bl_word_ok 0x6dcc 0x360) (hcont := fun rbC1a hkC1a => ?_)
  rcases hkC1a with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbC1a; rename_i simdC1a; cases simdC1a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_steps 6
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 1 zeroPoly))
    (dst := sp + 0x28b0#64) (src := sp + 0x7190#64) (len := 384)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x6cf0#64) (x21v := x21v) (x22v := x22v)
    hpl.ven_6de8 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x28b0 384) (sp_off_len_bound hsp_bnd 0x7190 384)
    (hw := trans_bl_word_ok 0x6de8 0x37c) (hcont := fun rbC1b hkC1b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x7190#64) ?_
  exact Reaches.mono_pre (by sep_frame) (hcont rbC1b hkC1b)

theorem step_pk_ser_tHat {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {sp x21v x22v : BitVec 64} {cap : Nat}
    {tHat16 : Fin 3 → Poly16} {aMat : Array (Array Poly)} {sHat eHat : Array Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (htHat : Vec3Represents 1664 tHat16
      (Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)))
    (hkeep : CalleeKeep sp (sp + 0x20d0#64) (sp + 0x08d0#64) x21v x22v rb)
    (hcont :
      let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
      let pk2 := ((List.range 3).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten
      ∀ rb' : MachineRegs,
        CalleeKeep sp (sp + 0x20d0#64) (sp + 0x2730#64) x21v x22v rb' →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6f10#64)
          (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
           StackBelow sp cap ∗ polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
           ptsTo (sp + 0x2730#64) .full pk2 ∗
           ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6b5c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗
       StackBelow sp cap ∗ polyVec3Sep (sp + 0x08d0#64) .full tHat16 ∗
       ptsToUninit (sp + 0x2730#64) 0x480 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) post := by
  let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
  have hcanon : ∀ (i : Fin 3) (idx : Nat), idx < 256 → (tHat.getD i.val zeroPoly).getD idx 0 < 3329 := by
    intro ⟨i, hi⟩ idx hidx
    have hget : tHat.getD i zeroPoly =
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly) := by
      simp [tHat, Array.getD, hi]
    rw [hget]; exact polyAdd_getD_lt_mlkemQ _ _ hidx
  have hor_6cf0 : (sp + 0x6cf0#64) ||| 0xc#64 = (sp + 0x6cf0#64) + 0xc#64 := by
    simpa only [BitVec.ofNat_eq_ofNat] using
      orr_0xc_eq_add (add_aligned16_mod16 (base := sp) (off := 0x6cf0) hsp16 (by decide))
  refine step_pk_ser_tHat_01 (R := R) hpl hsp16 hsp_bnd htHat hcanon hkeep fun rbC1b hkC1b => ?_
  -- 3. Preamble 2 (`+0x6dec .. +0x6e44`):
  rw [ptsToUninit_384_eq_slots24 (sp + 0x6cf0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_kp_subAtom (start := 0x6dec) (len := 0x58) pkZero2SubAtom rfl
    (trans_subBytes_eq 0x6dec 0x380 0x58) fun pl2 hlink2 => ?_
  rcases hkC1b with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbC1b; rename_i simd2; cases simd2
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_sub_steps to 0x58
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd, hor_6cf0]
  refine reaches_exit_kp_subAtom pkZero2SubAtom rfl hlink2 (endOff := 0x6e44)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsTo (sp + 0x28b0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
      ptsToUninit (sp + 0x2a30#64) 0x180 ∗
      ptsTo (sp + 0x6cf0#64) .full (List.replicate 384 0#8) ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) rfl ?_ ?_
  swap
  · rw [← slots24_zero_eq_ptsTo_384 (sp + 0x6cf0#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  -- Loop `tHat2` (`+0x6e44 .. +0x6edc`):
  have hx10_2 : sp + 0x08d0#64 = (sp + 0x0cd0#64) - 0x400#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine reaches_enter_kp_subAtom (start := 0x6e44) (len := 0x98) tHat2SubAtom rfl
    (trans_subBytes_eq 0x6e44 0x3d8 0x98) fun plL2 hlinkL2 => ?_
  refine with_kp_regs ?_; intro rbCur2
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_tHat2_loop (pl' := plL2) (sp := sp) (x21v := x21v) (x22v := x22v) (rb0 := rbCur2)
      (src := sp + 0x0cd0#64) (dst := sp + 0x6cf0#64)
      (htHat 2).1 (by decide) (htHat 2).2 (hcanon 2)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hx10_2 rfl (by dsimp only [rbCur2]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) rfl fun rbL2 hkL2 => ?_)
  refine reaches_exit_kp_subAtom tHat2SubAtom rfl hlinkL2 (endOff := 0x6edc)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsTo (sp + 0x28b0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
      ptsToUninit (sp + 0x2a30#64) 0x180 ∗
      ptsTo (sp + 0x6cf0#64) .full (byteEncode 12 (tHat.getD 2 zeroPoly)) ∗
      ptsToUninit (sp + 0x7190#64) 0x180 ∗ R) rfl ?_ (by sep_frame)
  rcases hkL2 with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbL2; rename_i simdL2; cases simdL2
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_steps 5
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 2 zeroPoly))
    (dst := sp + 0x7190#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x6cf0#64) (x21v := x21v) (x22v := x22v)
    hpl.ven_6ef0 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x7190 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := trans_bl_word_ok 0x6ef0 0x484) (hcont := fun rbC2a hkC2a => ?_)
  rcases hkC2a with ⟨hsp, hfp, h19, h20, h21, h22⟩; cases rbC2a; rename_i simdC2a; cases simdC2a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; cases h22.symm; subst hfp h19 h20
  kp_steps 6
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 2 zeroPoly))
    (dst := sp + 0x2a30#64) (src := sp + 0x7190#64) (len := 384)
    (x19v := sp + 0x20d0#64) (x20v := sp + 0x2730#64) (x21v := x21v) (x22v := x22v)
    hpl.ven_6f0c hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x2a30 384) (sp_off_len_bound hsp_bnd 0x7190 384)
    (hw := trans_bl_word_ok 0x6f0c 0x4a0) (hcont := fun rbC2b hkC2b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x7190#64) ?_
  let pk2 := ((List.range 3).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten
  have hpk2_eq := range3_map_flatten (fun i => byteEncode 12 (tHat.getD i zeroPoly))
  have hm_pk2 :
      (ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
       ptsTo (sp + 0x28b0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
       ptsTo (sp + 0x2a30#64) .full (byteEncode 12 (tHat.getD 2 zeroPoly))) =
      ptsTo (sp + 0x2730#64) .full pk2 := by
    have hm := merge_3x384 (sp + 0x2730#64) _ _ _ (byteEncode_length 12 (tHat.getD 0 zeroPoly))
      (byteEncode_length 12 (tHat.getD 1 zeroPoly)) (byteEncode_length 12 (tHat.getD 2 zeroPoly))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm; rw [hm, show pk2 = _ from hpk2_eq]
  have hm_tHat :
      (ptsTo (sp + 0x08d0#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
       ptsTo (sp + 0x0ad0#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
       ptsTo (sp + 0x0cd0#64) .full (poly32Bytes (PolyVec128 (tHat16 2)))) =
      polyVec3Sep (sp + 0x08d0#64) .full tHat16 := by
    unfold polyVec3Sep; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre ?_ (hcont rbC2b hkC2b)
  rw [← hm_pk2, ← hm_tHat]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans
