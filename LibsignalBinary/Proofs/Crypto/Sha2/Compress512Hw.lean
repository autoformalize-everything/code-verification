/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.BlockEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwLoop
meta import ProofLib
meta import GeneratedLean.CryptoAtoms

/-!
# `AbiCallOk` Verification of `aarch64_sha3::compress` (`Compress512Hw`)

Proves `aarch64_sha3_compress_atom_ok` (`48` B stack) for
`_RNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compress` in `GeneratedLean.CryptoAtoms`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  Reaches regsOwn StackBelow ptsTo Entails
  ptsTo_append ptsTo_length_le sepConj_mono_left sepConj_mono_right sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoVerification.E2E (Sha512State chunks128 sha512StateBytesLE)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom
  lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (bytesToU128LE)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv (u128ToBytesLE_bytesToU128LE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs (
  simdRev64 simdAdd2D simdExt8 sha512DoubleRound sha512KPair
  armv8Sha512InnerIter armv8Sha512Block128 packSha512State128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv (
  sha512StateBytesLE_eq_append
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.BlockEquiv (
  armv8Sha512Block128_eq_sha512CompressState chunks128_of_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase (
  leBytes128_eq_u128ToBytesLE zipSimdLanes_add64_eq_simdAdd2D
  Sha512Cst16Ctx Sha512Cst16PtsTo sha512Cst16Ctx_ptsTo
  Sha512AllIterK roData_lanon_allIterK setSha512WorkSimd setKPairConsts
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwLoop (
  sha512Atom sha512KAtom sha512Reaches
  aarch64_sha3_inner_4iters initHalf1Spec initHalf2Spec
  aarch64_sha3_init_half1 aarch64_sha3_init_half2 block128_glue
)

/-! ## 1. Context, `AbiSpec`, & Byte-Layout Helpers -/

/-- Persistent code and `.rodata` context required by `aarch64_sha3::compress`. -/
@[expose] def Aarch64Sha3Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
  RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ∗
  Sha512Cst16Ctx pl

instance instSepPersistentAarch64Sha3Ctx (pl : LinkPlacement) :
    SepPersistent (Aarch64Sha3Ctx pl) := by
  unfold Aarch64Sha3Ctx Sha512Cst16Ctx; infer_instance

/-- `AbiSpec` (`48` B stack) for `aarch64_sha3::compress(state, blocks_ptr, n_blocks)`. -/
@[expose] def aarch64Sha3CompressSpec (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 128 * nBlocks⌝ ∗
    (ptsTo statePtr .full (sha512StateBytesLE initState) ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    ptsTo statePtr .full
      (sha512StateBytesLE ((chunks128 blocksBytes).foldl sha512CompressState initState)) ∗
    ptsTo blocksPtr dqBlk blocksBytes

private theorem state_ptsTo_split (ptr : BitVec 64) (dq : Dfrac) (st : Sha512State) :
    let q := packSha512State128 st
    ptsTo ptr dq (sha512StateBytesLE st) =
      (ptsTo ptr dq (Arm64.leBytes128 q.1 ++ Arm64.leBytes128 q.2.1) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes128 q.2.2.1 ++ Arm64.leBytes128 q.2.2.2)) := by
  dsimp only []
  rw [sha512StateBytesLE_eq_append st, ← leBytes128_eq_u128ToBytesLE,
      ← leBytes128_eq_u128ToBytesLE, ← leBytes128_eq_u128ToBytesLE, ← leBytes128_eq_u128ToBytesLE,
      List.append_assoc (_ ++ _),
      ptsTo_append (by simp), show (Arm64.leBytes128 _ ++ Arm64.leBytes128 _).length = 32 by simp]

private theorem blk128_ptsTo_split (ptr : BitVec 64) (dq : Dfrac) {blk : List (BitVec 8)}
    (h : blk.length = 128) :
    let w (i : Nat) := bytesToU128LE ((blk.drop (16 * i)).take 16)
    ptsTo ptr dq blk =
      (ptsTo ptr dq (Arm64.leBytes128 (w 0) ++ Arm64.leBytes128 (w 1)) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes128 (w 2) ++ Arm64.leBytes128 (w 3)) ∗
       ptsTo (ptr + 64#64) dq (Arm64.leBytes128 (w 4) ++ Arm64.leBytes128 (w 5)) ∗
       ptsTo (ptr + 96#64) dq (Arm64.leBytes128 (w 6) ++ Arm64.leBytes128 (w 7))) := by
  dsimp only []
  let w (i : Nat) := bytesToU128LE ((blk.drop (16 * i)).take 16)
  let p (i : Nat) := Arm64.leBytes128 (w (2 * i)) ++ Arm64.leBytes128 (w (2 * i + 1))
  have hstep (i : Nat) (hi : i < 4) :
      blk.drop (32 * i) = p i ++ blk.drop (32 * (i + 1)) := by
    have hw (j : Nat) (hj : j < 8) : Arm64.leBytes128 (w j) = (blk.drop (16 * j)).take 16 := by
      dsimp only [w]
      rw [leBytes128_eq_u128ToBytesLE,
          u128ToBytesLE_bytesToU128LE (List.length_take_of_le (by rw [List.length_drop]; omega))]
    dsimp only [p]
    rw [hw (2 * i) (by omega), hw (2 * i + 1) (by omega), List.append_assoc,
        show 16 * (2 * i + 1) = 32 * i + 16 by omega, show 32 * (i + 1) = (32 * i + 16) + 16 by omega,
        show blk.drop ((32 * i + 16) + 16) = (blk.drop (32 * i + 16)).drop 16 by rw [List.drop_drop, Nat.add_comm],
        List.take_append_drop, show 16 * (2 * i) = 32 * i by omega,
        show blk.drop (32 * i + 16) = (blk.drop (32 * i)).drop 16 by rw [List.drop_drop, Nat.add_comm],
        List.take_append_drop]
  conv_lhs =>
    rw [show blk = blk.drop (32 * 0) from rfl, hstep 0 (by decide), hstep 1 (by decide),
        hstep 2 (by decide), hstep 3 (by decide),
        List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hplen (i : Nat) : (p i).length = 32 := by simp [p]
  rw [ptsTo_append (bs1 := p 0) (by simp [hplen]), hplen,
      ptsTo_append (bs1 := p 1) (by simp [hplen]), hplen,
      ptsTo_append (bs1 := p 2) (by simp [hplen]), hplen]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd, p, w]

/-! ## 2. Single-Block (`0x64 .. 0x348`) & Multi-Block Outer Loop -/

private structure Sha512Saved (a b : MachineRegs) : Prop where
  (sp : b.sp = a.sp := by rfl) (x30 : b.x30 = a.x30 := by rfl) (x0 : b.x0 = a.x0 := by rfl)
  (x19 : b.x19 = a.x19 := by rfl) (x20 : b.x20 = a.x20 := by rfl) (x21 : b.x21 = a.x21 := by rfl)
  (x22 : b.x22 = a.x22 := by rfl) (x23 : b.x23 = a.x23 := by rfl) (x24 : b.x24 = a.x24 := by rfl)
  (x25 : b.x25 = a.x25 := by rfl) (x26 : b.x26 = a.x26 := by rfl) (x27 : b.x27 = a.x27 := by rfl)
  (x28 : b.x28 = a.x28 := by rfl) (x29 : b.x29 = a.x29 := by rfl)
  (v14 : b.simd.v14 = a.simd.v14 := by rfl) (v15 : b.simd.v15 = a.simd.v15 := by rfl)

private theorem Sha512Saved.trans {a b c : MachineRegs}
    (h1 : Sha512Saved a b) (h2 : Sha512Saved b c) : Sha512Saved a c :=
  ⟨h2.sp.trans h1.sp, h2.x30.trans h1.x30, h2.x0.trans h1.x0,
   h2.x19.trans h1.x19, h2.x20.trans h1.x20, h2.x21.trans h1.x21, h2.x22.trans h1.x22,
   h2.x23.trans h1.x23, h2.x24.trans h1.x24, h2.x25.trans h1.x25, h2.x26.trans h1.x26,
   h2.x27.trans h1.x27, h2.x28.trans h1.x28, h2.x29.trans h1.x29,
   h2.v14.trans h1.v14, h2.v15.trans h1.v15⟩

section Loop
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}

private theorem aarch64_sha3_epilogue_add (endPtr kEndPtr : BitVec 64)
    (ab0 cd0 ef0 gh0 abF cdF efF ghF qOut0 qOut1 qOut2 qOut3 : BitVec 128)
    (sFinal : Vector (BitVec 128) 8)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx8 : rb.x8 = endPtr)
    (hq0 : simdAdd2D abF ab0 = qOut0) (hq1 : simdAdd2D cdF cd0 = qOut1)
    (hq2 : simdAdd2D efF ef0 = qOut2) (hq3 : simdAdd2D ghF gh0 = qOut3)
    (hcont : ∀ (rbOut : MachineRegs),
      Sha512Saved rb rbOut →
      rbOut.x8 = endPtr → rbOut.x9 = rb.x9 → rbOut.x1 = rb.x1 →
      rbOut.pstate = AtomSep.subPState rb.x1 endPtr →
      setKPairConsts { rbOut.simd with v0 := qOut0, v1 := qOut1, v2 := qOut2, v3 := qOut3 } =
        rbOut.simd →
      sha512Reaches onExit pl 0x344#64 (regsOwn rbOut ∗ R) post) :
    sha512Reaches onExit pl 0x330#64
      (regsOwn { rb with
         x10 := 0#64, x11 := kEndPtr,
         pstate := AtomSep.addPState 0xffffffffffffffff#64 1#64,
         simd := setSha512WorkSimd
           (setKPairConsts { rb.simd with v0 := ab0, v1 := cd0, v2 := ef0, v3 := gh0 })
           abF cdF efF ghF sFinal } ∗ R) post := by
  dsimp only [sha512Reaches, sha512Atom, setSha512WorkSimd, setKPairConsts]
  sym_steps to 0x344
  simp only [zipSimdLanes_add64_eq_simdAdd2D, hx8, hq0, hq1, hq2, hq3]
  sym_bind_regs rbOut
  exact hcont rbOut {} rfl rfl rfl rfl rfl

attribute [local irreducible]
  packSha512State128 sha512CompressState
  armv8Sha512InnerIter armv8Sha512Block128
  sha512DoubleRound simdAdd2D simdExt8 simdRev64 sha512KPair
  Arm64.evalCryptoSha512Reg2 Arm64.evalCryptoSha512Reg3 in
private theorem aarch64_sha3_one_block (bPtr endPtr : BitVec 64) (dqBlk : Dfrac)
    (curSt : Sha512State) {blk : List (BitVec 8)} (hblk : blk.length = 128)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hx9 : rb.x9 = pl.atomAddr sha512KAtom.id + 240#64) (hx8 : rb.x8 = endPtr)
    (hcont : ∀ (rb' : MachineRegs),
      Sha512Saved rb rb' →
      rb'.x8 = endPtr → rb'.x9 = pl.atomAddr sha512KAtom.id + 240#64 →
      rb'.x1 = bPtr + 128#64 → rb'.pstate = AtomSep.subPState (bPtr + 128#64) endPtr →
      setKPairConsts { rb'.simd with
        v0 := (packSha512State128 (sha512CompressState curSt blk)).1,
        v1 := (packSha512State128 (sha512CompressState curSt blk)).2.1,
        v2 := (packSha512State128 (sha512CompressState curSt blk)).2.2.1,
        v3 := (packSha512State128 (sha512CompressState curSt blk)).2.2.2 } = rb'.simd →
      sha512Reaches onExit pl 0x344#64
        (regsOwn rb' ∗ ptsTo bPtr dqBlk blk ∗ Sha512AllIterK pl ∗ R) post) :
    let q0 := packSha512State128 curSt
    sha512Reaches onExit pl 0x64#64
      (regsOwn { rb with
         x1 := bPtr,
         simd := setKPairConsts { rb.simd with v0 := q0.1, v1 := q0.2.1, v2 := q0.2.2.1, v3 := q0.2.2.2 } } ∗
       ptsTo bPtr dqBlk blk ∗ Sha512AllIterK pl ∗ R) post := by
  intro q0
  let w (i : Nat) := bytesToU128LE ((blk.drop (16 * i)).take 16)
  let p (i : Nat) := Arm64.leBytes128 (w (2 * i)) ++ Arm64.leBytes128 (w (2 * i + 1))
  let blkP := ptsTo bPtr dqBlk (p 0) ∗ ptsTo (bPtr + 32#64) dqBlk (p 1) ∗
    ptsTo (bPtr + 64#64) dqBlk (p 2) ∗ ptsTo (bPtr + 96#64) dqBlk (p 3)
  have hsplit : ptsTo bPtr dqBlk blk = blkP := blk128_ptsTo_split bPtr dqBlk hblk
  rcases h1 : initHalf1Spec q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    with ⟨⟨ab4, cd4, ef4, gh4⟩, ⟨s0, s1, s2, s3, s4, s5⟩⟩
  refine Reaches.mono_pre (by rw [hsplit]; dsimp only [blkP]; sep_perm)
    (aarch64_sha3_init_half1 bPtr dqBlk q0.1 q0.2.1 q0.2.2.1 q0.2.2.2
      (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) h1 rb
      (ptsTo (bPtr + 96#64) dqBlk (p 3) ∗ Sha512AllIterK pl ∗ R) post ?_)
  intro v8m v9m v27m v30m
  let rbMid : MachineRegs := { rb with x10 := 0xfffffffffffffffc#64, x11 := rb.x9 }
  have h2 := @aarch64_sha3_init_half2 onExit pl bPtr dqBlk q0.1 q0.2.1 q0.2.2.1 q0.2.2.2
    ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5 (w 6) (w 7) v8m v9m v27m v30m rbMid
    (ptsTo bPtr dqBlk (p 0) ∗ ptsTo (bPtr + 32#64) dqBlk (p 1) ∗
     ptsTo (bPtr + 64#64) dqBlk (p 2) ∗ Sha512AllIterK pl ∗ R) post
  dsimp only [rbMid, p] at h2
  refine Reaches.mono_pre (by sep_perm) (h2 ?_)
  intro v8i v9i v10i v11i
  dsimp (config := { zeta := true, zetaDelta := false, failIfUnchanged := false }) only []
  rcases hout2 : initHalf2Spec ab4 cd4 ef4 gh4 s0 s1 s2 s3 s4 s5 (w 6) (w 7)
    with ⟨⟨ab8, cd8, ef8, gh8⟩, sInit⟩
  dsimp (config := { zeta := false, zetaDelta := false, failIfUnchanged := false }) only []
  let rbIn : MachineRegs := { rb with
    x1 := bPtr + 128#64,
    simd := setKPairConsts { rb.simd with
      v0 := q0.1, v1 := q0.2.1, v2 := q0.2.2.1, v3 := q0.2.2.2,
      v8 := v8i, v9 := v9i, v10 := v10i, v11 := v11i } }
  have h4 := @aarch64_sha3_inner_4iters onExit pl ab8 cd8 ef8 gh8 sInit rbIn (blkP ∗ R) post
  dsimp only [rbIn, blkP, p] at h4
  refine Reaches.mono_pre (by rw [hx9]; sep_perm) (h4 ?_)
  intro v8f v9f v10f v11f v12f v13f
  dsimp (config := { zeta := true, zetaDelta := false, failIfUnchanged := false }) only []
  rcases hst1 : armv8Sha512InnerIter 0 ((ab8, cd8, ef8, gh8), sInit) with ⟨p1, s1_it⟩
  rcases hst2 : armv8Sha512InnerIter 1 (p1, s1_it) with ⟨p2, s2_it⟩
  rcases hst3 : armv8Sha512InnerIter 2 (p2, s2_it) with ⟨p3, s3_it⟩
  rcases hst4 : armv8Sha512InnerIter 3 (p3, s3_it) with ⟨⟨abF, cdF, efF, ghF⟩, sFinal⟩
  dsimp (config := { zeta := false, zetaDelta := false, failIfUnchanged := false }) only []
  have hglue : (simdAdd2D abF q0.1, simdAdd2D cdF q0.2.1,
      simdAdd2D efF q0.2.2.1, simdAdd2D ghF q0.2.2.2) =
      packSha512State128 (sha512CompressState curSt blk) := by
    have hg := block128_glue q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 blk h1
    dsimp (config := { zeta := true, zetaDelta := false, failIfUnchanged := false }) only [] at hg
    rw [hout2] at hg
    dsimp (config := { zeta := false, zetaDelta := false, failIfUnchanged := false }) only [] at hg
    rw [hst1, hst2, hst3, hst4] at hg
    exact hg.trans (armv8Sha512Block128_eq_sha512CompressState curSt blk hblk)
  let qN := packSha512State128 (sha512CompressState curSt blk)
  refine aarch64_sha3_epilogue_add endPtr (pl.atomAddr sha512KAtom.id + 752#64)
    q0.1 q0.2.1 q0.2.2.1 q0.2.2.2 abF cdF efF ghF qN.1 qN.2.1 qN.2.2.1 qN.2.2.2 sFinal
    { rb with
      x1 := bPtr + 128#64,
      simd := { rb.simd with
        v8 := v8f, v9 := v9f, v10 := v10f, v11 := v11f, v12 := v12f, v13 := v13f } }
    (Sha512AllIterK pl ∗ blkP ∗ R) post hx8
    (congrArg Prod.fst hglue) (congrArg (fun p => p.2.1) hglue)
    (congrArg (fun p => p.2.2.1) hglue) (congrArg (fun p => p.2.2.2) hglue) ?_
  intro rbOut hsav hx8' hx9' hx1' hpstate hsimd'
  refine Reaches.mono_pre (by rw [hsplit]; sep_perm)
    (hcont rbOut (Sha512Saved.trans {} hsav) hx8' (hx9'.trans hx9) hx1' hpstate hsimd')

private theorem chunks128_cons_of_len {bs : List (BitVec 8)} {k : Nat}
    (h : bs.length = 128 * (k + 1)) :
    chunks128 bs = bs.take 128 :: chunks128 (bs.drop 128) := by
  rw [chunks128_eq_map_range, chunks128_eq_map_range]
  have hd1 : bs.length / 128 = k + 1 := by omega
  have hd2 : (bs.drop 128).length / 128 = k := by rw [List.length_drop]; omega
  rw [hd1, hd2, List.range_succ_eq_map, List.map_cons, Nat.mul_zero, List.drop_zero, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  dsimp only [Function.comp_apply]
  rw [List.drop_drop, show 128 + 128 * i = 128 * (i + 1) by omega]

private theorem add128_bne_end_true (p : BitVec 64) {r : Nat} (hb : 128 * (r + 2) ≤ 2 ^ 64) :
    ((p + 128#64) != (p + BitVec.ofNat 64 (128 * (r + 2)))) = true := by
  rw [bne_iff_ne]; intro heq
  have hp := p.isLt; have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

private abbrev StateLoaded (sm : AtomSep.SimdRegs) (st : Sha512State) : Prop :=
  let q := packSha512State128 st
  sm.v0 = q.1 ∧ sm.v1 = q.2.1 ∧ sm.v2 = q.2.2.1 ∧ sm.v3 = q.2.2.2

private theorem rb_eq_of_x1_simd {rb : MachineRegs} {bPtr : BitVec 64} {st : Sha512State}
    (hx1 : rb.x1 = bPtr)
    (hsimd : let q := packSha512State128 st
      setKPairConsts { rb.simd with v0 := q.1, v1 := q.2.1, v2 := q.2.2.1, v3 := q.2.2.2 } = rb.simd) :
    ({ rb with
        x1 := bPtr,
        simd := setKPairConsts { rb.simd with
          v0 := (packSha512State128 st).1, v1 := (packSha512State128 st).2.1,
          v2 := (packSha512State128 st).2.2.1, v3 := (packSha512State128 st).2.2.2 } } : MachineRegs) = rb := by
  rw [hsimd, ← hx1]

private theorem aarch64_sha3_loop (dqBlk : Dfrac) :
    ∀ (rem : Nat) (bPtr : BitVec 64) (curBytes : List (BitVec 8)) (curSt : Sha512State)
      (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      curBytes.length = 128 * (rem + 1) → 128 * (rem + 1) ≤ 2 ^ 64 →
      rb.x1 = bPtr → rb.x8 = bPtr + BitVec.ofNat 64 (128 * (rem + 1)) →
      rb.x9 = pl.atomAddr sha512KAtom.id + 240#64 →
      (let q := packSha512State128 curSt
       setKPairConsts { rb.simd with v0 := q.1, v1 := q.2.1, v2 := q.2.2.1, v3 := q.2.2.2 } = rb.simd) →
      (∀ (rb' : MachineRegs),
        Sha512Saved rb rb' →
        StateLoaded rb'.simd ((chunks128 curBytes).foldl sha512CompressState curSt) →
        sha512Reaches onExit pl 0x348#64 (regsOwn rb' ∗ ptsTo bPtr dqBlk curBytes ∗ Sha512AllIterK pl ∗ R) post) →
      sha512Reaches onExit pl 0x64#64 (regsOwn rb ∗ ptsTo bPtr dqBlk curBytes ∗ Sha512AllIterK pl ∗ R) post
  | 0, bPtr, curBytes, curSt, rb, R, post, hlen, _hbnd, hx1, hx8, hx9, hsimd, hpost => by
    have hchunks : chunks128 curBytes = [curBytes] := by
      rw [chunks128_cons_of_len hlen, List.take_of_length_le (by omega),
          chunks128_of_lt _ (by rw [List.length_drop]; omega)]
    rw [← rb_eq_of_x1_simd hx1 hsimd]
    refine aarch64_sha3_one_block bPtr (bPtr + 128#64) dqBlk curSt (by omega) rb R post hx9 hx8 ?_
    intro rb' hsav _ _ _ hpstate hsimd'
    dsimp only [sha512Reaches, sha512Atom]
    rw [show rb' = { rb' with pstate := AtomSep.subPState (bPtr + 128#64) (bPtr + 128#64) } by rw [← hpstate]]
    sym_branch
    have hk := hpost { rb' with pstate := AtomSep.subPState (bPtr + 128#64) (bPtr + 128#64) } (hsav.trans {})
    rw [hchunks, List.foldl_cons, List.foldl_nil] at hk
    exact hk (by dsimp only [StateLoaded]; rw [← hsimd']; exact ⟨rfl, rfl, rfl, rfl⟩)
  | rem + 1, bPtr, curBytes, curSt, rb, R, post, hlen, hbnd, hx1, hx8, hx9, hsimd, hpost => by
    have hsplit : ptsTo bPtr dqBlk curBytes =
        (ptsTo bPtr dqBlk (curBytes.take 128) ∗ ptsTo (bPtr + 128#64) dqBlk (curBytes.drop 128)) := by
      conv => lhs; rw [← List.take_append_drop 128 curBytes]
      rw [ptsTo_append (by rw [List.length_take_of_le (by omega), List.length_drop]; omega),
          List.length_take_of_le (by omega)]
    refine Reaches.mono_pre (by rw [hsplit, ← rb_eq_of_x1_simd hx1 hsimd]; sep_perm)
      (aarch64_sha3_one_block (blk := curBytes.take 128)
        bPtr (bPtr + BitVec.ofNat 64 (128 * (rem + 2))) dqBlk curSt
        (List.length_take_of_le (by omega)) rb
        (ptsTo (bPtr + 128#64) dqBlk (curBytes.drop 128) ∗ R) post hx9 hx8 ?_)
    intro rb1 hsav1 hx8_1 hx9_1 hx1_1 hpstate1 hsimd1
    dsimp only [sha512Reaches, sha512Atom]
    rw [show rb1 = { rb1 with
        pstate := AtomSep.subPState (bPtr + 128#64) (bPtr + BitVec.ofNat 64 (128 * (rem + 2))) } by rw [← hpstate1]]
    sym_branch hbr
    · have hend : bPtr + BitVec.ofNat 64 (128 * (rem + 2)) =
          (bPtr + 128#64) + BitVec.ofNat 64 (128 * (rem + 1)) := by
        rw [AtomSep.atomAddr_add_off_add, show 128 + 128 * (rem + 1) = 128 * (rem + 2) by omega]
      refine Reaches.mono_pre (by sep_perm)
        (aarch64_sha3_loop dqBlk rem (bPtr + 128#64) (curBytes.drop 128)
          (sha512CompressState curSt (curBytes.take 128))
          { rb1 with pstate := AtomSep.subPState (bPtr + 128#64) (bPtr + BitVec.ofNat 64 (128 * (rem + 2))) }
          (ptsTo bPtr dqBlk (curBytes.take 128) ∗ R) post
          (by rw [List.length_drop]; omega) (by omega)
          hx1_1 (hx8_1.trans hend) hx9_1 hsimd1 ?_)
      intro rb2 hsav2 hst2
      have hk := hpost rb2 ((hsav1.trans {}).trans hsav2)
      rw [chunks128_cons_of_len hlen, List.foldl_cons] at hk
      exact Reaches.mono_pre (by rw [hsplit]; sep_perm) (hk hst2)
    · exfalso; rw [add128_bne_end_true bPtr hbnd] at hbr; cases hbr

end Loop

/-! ## 3. Top-Level `AbiCallOk` Theorem (`aarch64_sha3_compress_atom_ok`) -/

private theorem lsl7_ofNat (n : Nat) :
    (BitVec.ofNat 64 n <<< 7) = BitVec.ofNat 64 (128 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((n % 2 ^ 64) * 128) % 2 ^ 64 = (128 * n) % 2 ^ 64
  rw [Nat.mul_comm 128 n, Nat.mod_mul_mod]

private theorem ofNat_succ_beq_zero_false {m : Nat} (hb : 128 * (m + 1) ≤ 2 ^ 64) :
    (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
  apply beq_false_of_ne; intro heq
  have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega

/-- `rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom` satisfies `aarch64Sha3CompressSpec`. -/
theorem aarch64_sha3_compress_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ Aarch64Sha3Ctx pl)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id)
      ctx
      (aarch64Sha3CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  refine AbiCallOk.mono_ctx hctx ?_
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [aarch64Sha3CompressSpec]
  have hpure : ∀ {A B C R : SepProp} {φ : Prop} {pc post},
      (φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) →
      Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := fun h =>
    Reaches.mono_pre (by sep_perm) (Reaches.pure_left h)
  refine hpure fun ⟨hx0, hx1, hx2, hblk_len⟩ => ?_
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (ptsTo_length_le blocksPtr dqBlk blocksBytes))))) fun hbnd_raw => ?_
  have hbnd : 128 * nBlocks ≤ 2 ^ 64 := by omega
  cases nBlocks with
  | zero =>
    rw [show rb0 = { rb0 with x0 := statePtr, x1 := blocksPtr, x2 := 0#64 } by rw [← hx0, ← hx1, ← hx2],
        chunks128_of_lt _ (by omega), List.foldl_nil, state_ptsTo_split statePtr .full initState]
    dsimp only [Aarch64Sha3Ctx]
    sym_steps to 0x08; sym_branch; sym_steps to 0x35c; sym_ret
  | succ m =>
    have hext : Aarch64Sha3Ctx pl ⊢
        CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
        Sha512AllIterK pl ∗ Sha512Cst16PtsTo pl := by
      unfold Aarch64Sha3Ctx
      exact sepConj_mono_right _ (Entails.trans
        (sepConj_mono_left _ (roData_lanon_allIterK pl))
        (sepConj_mono_right _ (sha512Cst16Ctx_ptsTo pl)))
    refine Reaches.mono_pre (sepConj_mono_left _ hext) ?_
    rw [show rb0 = { rb0 with x0 := statePtr, x1 := blocksPtr, x2 := BitVec.ofNat 64 (m + 1) } by
          rw [← hx0, ← hx1, ← hx2],
        state_ptsTo_split statePtr .full initState]
    dsimp only [Sha512Cst16PtsTo]
    sym_steps to 0x08
    sym_branch hcbz
    · exfalso; rw [ofNat_succ_beq_zero_false hbnd] at hcbz; cases hcbz
    · sym_stack_alloc 48
      stack_frame split (rb0.sp - 48#64) [16, 16, 16]
      sym_chunk_steps (chunk := 10) to 0x64
      rw [lsl7_ofNat]
      sym_bind_regs rbPro
      have hx9_pro : rbPro.x9 =
          pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id + 240#64 := by
        change (pl.atomAddr _ + 0#64) + 240#64 = _; rw [BitVec.add_zero]; rfl
      let q0 := packSha512State128 initState
      refine Reaches.mono_pre (by dsimp only [Sha512Cst16PtsTo]; sep_perm)
        (aarch64_sha3_loop (pl := pl) dqBlk m blocksPtr blocksBytes initState rbPro
          (Sha512Cst16PtsTo pl ∗
           ptsTo (rb0.sp - 48#64) .full
             (Arm64.leBytes64 (rb0.simd.v13.truncate 64) ++ Arm64.leBytes64 (rb0.simd.v12.truncate 64)) ∗
           ptsTo ((rb0.sp - 48#64) + 16#64) .full
             (Arm64.leBytes64 (rb0.simd.v11.truncate 64) ++ Arm64.leBytes64 (rb0.simd.v10.truncate 64)) ∗
           ptsTo ((rb0.sp - 48#64) + 32#64) .full
             (Arm64.leBytes64 (rb0.simd.v9.truncate 64) ++ Arm64.leBytes64 (rb0.simd.v8.truncate 64)) ∗
           StackBelow (rb0.sp - 48#64) 0 ∗
           ptsTo statePtr .full (Arm64.leBytes128 q0.1 ++ Arm64.leBytes128 q0.2.1) ∗
           ptsTo (statePtr + 32#64) .full (Arm64.leBytes128 q0.2.2.1 ++ Arm64.leBytes128 q0.2.2.2))
          _ hblk_len hbnd rfl rfl hx9_pro rfl ?_)
      intro rbEnd hsavE ⟨hv0E, hv1E, hv2E, hv3E⟩
      let finSt := (chunks128 blocksBytes).foldl sha512CompressState initState
      let qFin := packSha512State128 finSt
      have hrbE : rbEnd = { rbEnd with
          sp := rbPro.sp, x30 := rbPro.x30, x0 := rbPro.x0,
          x19 := rbPro.x19, x20 := rbPro.x20, x21 := rbPro.x21, x22 := rbPro.x22,
          x23 := rbPro.x23, x24 := rbPro.x24, x25 := rbPro.x25, x26 := rbPro.x26,
          x27 := rbPro.x27, x28 := rbPro.x28, x29 := rbPro.x29,
          simd := { rbEnd.simd with
            v0 := qFin.1, v1 := qFin.2.1, v2 := qFin.2.2.1, v3 := qFin.2.2.2,
            v14 := rbPro.simd.v14, v15 := rbPro.simd.v15 } } := by
        rw [← hsavE.sp, ← hsavE.x30, ← hsavE.x0, ← hsavE.x19, ← hsavE.x20, ← hsavE.x21,
            ← hsavE.x22, ← hsavE.x23, ← hsavE.x24, ← hsavE.x25, ← hsavE.x26, ← hsavE.x27,
            ← hsavE.x28, ← hsavE.x29, ← hsavE.v14, ← hsavE.v15, ← hv0E, ← hv1E, ← hv2E, ← hv3E]
      rw [hrbE, state_ptsTo_split statePtr .full finSt]
      dsimp only [sha512Reaches, sha512Atom, rbPro, Sha512Cst16PtsTo]
      sym_steps to 0x35c
      stack_frame join (rb0.sp - 48#64); sym_stack_free; sym_ret

end LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw
