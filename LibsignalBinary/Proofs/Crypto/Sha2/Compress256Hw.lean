/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase
import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure
meta import ProofLib
meta import GeneratedLean.CryptoAtoms

/-!
# `AbiCallOk` Verification of `sha2::sha256::aarch64_sha2::compress` (`Compress256Hw`)

Proves the layout-independent multi-block `AbiCallOk` contract (`aarch64_sha2_compress_atom_ok`) for
`_RNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compress` in `GeneratedLean.CryptoAtoms`,
handling both `nBlocks = 0` (`cbz x2, 0x22c`) and arbitrary multi-block compression `nBlocks ≥ 1`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  Reaches regsOwn ptsTo Entails
  ptsTo_append ptsTo_length_le sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HMAC (ShaState chunks64)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (
  sha256CompressState chunks64_eq_map_range
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs (
  packSha256State128 shaStateBytes
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (chunks64_of_length_lt)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase (
  Sha2Cst16Loaded Sha2Cst16PtsTo sha2Cst16Loaded_ptsTo shaStateBytes_ptsTo_pair
  HwSavedRegs HwSavedInv hw_one_block
)

export LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwBase (Sha2Cst16Loaded)

/-! ## 1. Pure `chunks64` & Loop-Condition Lemmas -/

private theorem chunks64_cons_of_len {bs : List (BitVec 8)} {k : Nat}
    (h : bs.length = 64 * (k + 1)) :
    chunks64 bs = bs.take 64 :: chunks64 (bs.drop 64) := by
  rw [chunks64_eq_map_range, chunks64_eq_map_range]
  have hd1 : bs.length / 64 = k + 1 := by omega
  have hd2 : (bs.drop 64).length / 64 = k := by rw [List.length_drop]; omega
  rw [hd1, hd2, List.range_succ_eq_map, List.map_cons, Nat.mul_zero, List.drop_zero, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  dsimp only [Function.comp_apply]
  rw [List.drop_drop, show 64 + 64 * i = 64 * (i + 1) by omega]

private theorem lsl6_ofNat (n : Nat) :
    (BitVec.ofNat 64 n <<< 6) = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((n % 2 ^ 64) * 64) % 2 ^ 64 = (64 * n) % 2 ^ 64
  rw [Nat.mul_comm 64 n, Nat.mod_mul_mod]

private theorem ofNat_succ_beq_zero_false {m : Nat} (hb : 64 * (m + 1) ≤ 2 ^ 64) :
    (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
  apply beq_false_of_ne; intro heq
  have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht; omega

private theorem add64_ne_end_of_rem (p : BitVec 64) {r : Nat} (hb : 64 * (r + 2) ≤ 2 ^ 64) :
    ((p + 64#64) != (p + BitVec.ofNat 64 (64 * (r + 2)))) = true := by
  rw [bne_iff_ne]; intro heq
  have hp := p.isLt; have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

/-! ## 2. Multi-Block Hardware Loop (`0x94..0x224`) -/

private theorem hw_block_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rbSave : MachineRegs} {statePtr : BitVec 64} (dqBlk : Dfrac) :
    ∀ (rem : Nat) (bPtr : BitVec 64) (curBytes : List (BitVec 8)) (curSt : ShaState)
      (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      curBytes.length = 64 * (rem + 1) →
      64 * (rem + 1) ≤ 2 ^ 64 →
      HwSavedInv rbSave rb statePtr (bPtr + BitVec.ofNat 64 (64 * (rem + 1))) →
      rb.x1 = bPtr →
      rb.simd.v1 = (packSha256State128 curSt).1 →
      rb.simd.v0 = (packSha256State128 curSt).2 →
      (∀ rbEnd : MachineRegs,
        HwSavedInv rbSave rbEnd statePtr (bPtr + BitVec.ofNat 64 (64 * (rem + 1))) →
        rbEnd.simd.v1 =
          (packSha256State128 ((chunks64 curBytes).foldl sha256CompressState curSt)).1 →
        rbEnd.simd.v0 =
          (packSha256State128 ((chunks64 curBytes).foldl sha256CompressState curSt)).2 →
        Reaches onExit
          (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x224#64)
          (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
           regsOwn rbEnd ∗ ptsTo bPtr dqBlk curBytes ∗ R) post) →
      Reaches onExit
        (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id + 0x94#64)
        (CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
         regsOwn rb ∗ ptsTo bPtr dqBlk curBytes ∗ R) post
  | 0, bPtr, curBytes, curSt, rb, R, post, hlen, _hbnd, hinv, hx1, hv1, hv0, hpost => by
    have h64 : curBytes.length = 64 := by omega
    have hchunks : chunks64 curBytes = [curBytes] := by
      rw [chunks64_cons_of_len hlen, List.take_of_length_le (by omega),
          chunks64_of_length_lt (by rw [List.length_drop]; omega)]
    refine hw_one_block hinv h64 hx1 hv1 hv0 fun rb' hinv' _hx1' hps' hv1' hv0' => ?_
    rw [show rb' = { rb' with pstate := AtomSep.subPState (bPtr + 64#64) (bPtr + 64#64) } by
      rw [← hps']]
    sym_branch hbr
    sym_bind_regs rbBr
    have hk := hpost rbBr ⟨hinv'.cs.trans {}, hinv'.x30, hinv'.x0, hinv'.x8, hinv'.ks⟩
    rw [hchunks, List.foldl_cons, List.foldl_nil] at hk
    exact Reaches.mono_pre (by sep_perm) (hk hv1' hv0')
  | rem + 1, bPtr, curBytes, curSt, rb, R, post, hlen, hbnd, hinv, hx1, hv1, hv0, hpost => by
    have h64_take : (curBytes.take 64).length = 64 := List.length_take_of_le (by omega)
    have hsplit : ptsTo bPtr dqBlk curBytes =
        (ptsTo bPtr dqBlk (curBytes.take 64) ∗ ptsTo (bPtr + 64#64) dqBlk (curBytes.drop 64)) := by
      conv_lhs => rw [← List.take_append_drop 64 curBytes]
      rw [ptsTo_append (by rw [h64_take, List.length_drop]; omega), h64_take]
    refine Reaches.mono_pre (by rw [hsplit]; sep_perm)
      (hw_one_block (dqBlk := dqBlk) (blk := curBytes.take 64)
        (R := ptsTo (bPtr + 64#64) dqBlk (curBytes.drop 64) ∗ R)
        hinv h64_take hx1 hv1 hv0
        fun rb1 hinv1 hx1_1 hps1 hv1_1 hv0_1 => ?_)
    rw [show rb1 = { rb1 with
        pstate := AtomSep.subPState (bPtr + 64#64) (bPtr + BitVec.ofNat 64 (64 * (rem + 2))) } by
      rw [← hps1]]
    sym_branch hbr
    · sym_bind_regs rbBr
      have hend_eq : bPtr + BitVec.ofNat 64 (64 * (rem + 2)) =
          (bPtr + 64#64) + BitVec.ofNat 64 (64 * (rem + 1)) := by
        rw [AtomSep.atomAddr_add_off_add, show 64 + 64 * (rem + 1) = 64 * (rem + 2) by omega]
      have hinv1' : HwSavedInv rbSave rbBr
          statePtr ((bPtr + 64#64) + BitVec.ofNat 64 (64 * (rem + 1))) :=
        ⟨hinv1.cs.trans {}, hinv1.x30, hinv1.x0, hinv1.x8.trans hend_eq, hinv1.ks⟩
      refine Reaches.mono_pre (by sep_perm)
        (hw_block_loop (onExit := onExit) (pl := pl) dqBlk rem (bPtr + 64#64) (curBytes.drop 64)
          (sha256CompressState curSt (curBytes.take 64)) rbBr
          (ptsTo bPtr dqBlk (curBytes.take 64) ∗ R) post
          (by rw [List.length_drop]; omega) (by omega) hinv1' hx1_1 hv1_1 hv0_1 ?_)
      intro rbEnd hinvE hv1E hv0E
      have hk := hpost rbEnd ⟨hinvE.cs, hinvE.x30, hinvE.x0, hinvE.x8.trans hend_eq.symm, hinvE.ks⟩
      rw [chunks64_cons_of_len hlen, List.foldl_cons] at hk
      exact Reaches.mono_pre (by rw [hsplit]; sep_perm) (hk hv1E hv0E)
    · exfalso; rw [add64_ne_end_of_rem bPtr hbnd] at hbr; cases hbr

/-! ## 3. `AbiSpec` & Top-Level `aarch64_sha2_compress_atom_ok` -/

/-- `AbiSpec` for `_RNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compress` (`32` B stack). -/
@[expose] def aarch64Sha2CompressSpec
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 64 * nBlocks⌝ ∗
    (ptsTo statePtr .full (shaStateBytes initState) ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    ptsTo statePtr .full
      (shaStateBytes ((chunks64 blocksBytes).foldl sha256CompressState initState)) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-- `rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom` satisfies
`aarch64Sha2CompressSpec` (`0-sorry`). -/
theorem aarch64_sha2_compress_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl)
    (hcst : ctx ⊢ Sha2Cst16Loaded pl)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id) ctx
      (aarch64Sha2CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  apply AbiCallOk.of_exact_stack; intro rb0 _hsp0
  dsimp only [aarch64Sha2CompressSpec]
  have hpure : ∀ {A B C R : SepProp} {φ : Prop} {pc post},
      (φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) →
      Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := fun h =>
    Reaches.mono_pre (by sep_perm) (Reaches.pure_left h)
  refine hpure fun ⟨hx0, hx1, hx2, hblk_len⟩ => ?_
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (ptsTo_length_le blocksPtr dqBlk blocksBytes))))) fun hbnd_raw => ?_
  have hbnd : 64 * nBlocks ≤ 2 ^ 64 := by omega
  have hctx_dup : ctx ⊢
      ctx ∗ CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
      Sha2Cst16PtsTo pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono hcode (Entails.trans hcst (sha2Cst16Loaded_ptsTo pl)))))
  cases nBlocks with
  | zero =>
    rw [show rb0 = { rb0 with x0 := statePtr, x1 := blocksPtr, x2 := 0#64 } by rw [← hx0, ← hx1, ← hx2],
        chunks64_of_length_lt (by omega), List.foldl_nil, shaStateBytes_ptsTo_pair statePtr .full initState]
    refine Reaches.mono_pre (sepConj_mono_left _ hctx_dup) ?_
    sym_steps; sym_ret
  | succ m =>
    rw [show rb0 = { rb0 with x0 := statePtr, x1 := blocksPtr, x2 := BitVec.ofNat 64 (m + 1) } by
          rw [← hx0, ← hx1, ← hx2],
        shaStateBytes_ptsTo_pair statePtr .full initState,
        shaStateBytes_ptsTo_pair statePtr .full
          ((chunks64 blocksBytes).foldl sha256CompressState initState)]
    refine Reaches.mono_pre (sepConj_mono_left _ hctx_dup) ?_
    dsimp only [Sha2Cst16PtsTo]
    sym_step
    sym_branch hcbz
    · exfalso; rw [ofNat_succ_beq_zero_false hbnd] at hcbz; cases hcbz
    · sym_stack_alloc 32
      sym_chunk_steps (chunk := 10) to 0x94
      sym_bind_regs rbLoop0
      have hvEnd : blocksPtr + (BitVec.ofNat 64 (m + 1) <<< 6) =
          blocksPtr + BitVec.ofNat 64 (64 * (m + 1)) := by rw [lsl6_ofNat]
      have hinv0 : HwSavedInv rbLoop0 rbLoop0 statePtr
          (blocksPtr + BitVec.ofNat 64 (64 * (m + 1))) :=
        ⟨HwSavedRegs.refl _, rfl, rfl, hvEnd, rfl⟩
      refine Reaches.mono_pre (by dsimp only [Sha2Cst16PtsTo]; sep_perm)
        (hw_block_loop (onExit := onExit) (pl := pl) dqBlk m blocksPtr blocksBytes initState rbLoop0
          (ctx ∗ Sha2Cst16PtsTo pl ∗ AtomSep.StackBelow (rb0.sp - 32#64) 0 ∗
           ptsTo (rb0.sp - 32#64) .full (leBytes64 (rb0.simd.v10.truncate 64)) ∗
           AtomSep.ptsToUninit ((rb0.sp - 32#64) + 8#64) 8 ∗
           ptsTo ((rb0.sp - 32#64) + 16#64) .full
             (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
           AtomSep.ptsToU128 statePtr .full (packSha256State128 initState).1 ∗
           AtomSep.ptsToU128 (statePtr + 16#64) .full (packSha256State128 initState).2)
          _ hblk_len hbnd hinv0 rfl rfl rfl ?_)
      intro rbEnd hinvE hv1E hv0E
      rcases hinvE with ⟨hcsE, hx30E, hx0E, _hx8E, _hksE⟩
      let qFin := packSha256State128 ((chunks64 blocksBytes).foldl sha256CompressState initState)
      have hrbEnd : rbEnd = { rbEnd with
          sp := rb0.sp - 32#64, x0 := statePtr, x30 := rb0.x30,
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29,
          simd := { rbEnd.simd with v1 := qFin.1, v0 := qFin.2 } } := by
        change rbEnd = { rbEnd with
          sp := rbLoop0.sp, x0 := statePtr, x30 := rbLoop0.x30,
          x19 := rbLoop0.x19, x20 := rbLoop0.x20, x21 := rbLoop0.x21, x22 := rbLoop0.x22,
          x23 := rbLoop0.x23, x24 := rbLoop0.x24, x25 := rbLoop0.x25, x26 := rbLoop0.x26,
          x27 := rbLoop0.x27, x28 := rbLoop0.x28, x29 := rbLoop0.x29,
          simd := { rbEnd.simd with v1 := qFin.1, v0 := qFin.2 } }
        rw [hcsE.sp, hcsE.x19, hcsE.x20, hcsE.x21, hcsE.x22, hcsE.x23, hcsE.x24, hcsE.x25,
            hcsE.x26, hcsE.x27, hcsE.x28, hcsE.x29, ← hx0E, ← hx30E, ← hv1E, ← hv0E]
      rw [hrbEnd]
      sym_steps to 0x230
      stack_frame join (rb0.sp - 32#64)
      sym_stack_free
      sym_step
      sym_bind_regs rbRet
      refine Reaches.mono_post (fun _ => sepConj_mono_right _ (Entails.trans ?_ (AtomSep.sepExists_intro _ rbRet)))
        (Reaches.refl onExit rb0.x30 _)
      have hd_zext (v : BitVec 128) : ((v.setWidth 64).setWidth 128).setWidth 64 = v.setWidth 64 :=
        BitVec.setWidth_setWidth_of_le (v.setWidth 64) (by omega)
      have hcs_final : CalleeSavedPreserved
          { rb0 with x0 := statePtr, x1 := blocksPtr, x2 := BitVec.ofNat 64 (m + 1) } rbRet := by
        constructor <;> simp [rbRet, rbLoop0, BitVec.truncate_eq_setWidth, hd_zext,
          hcsE.d11.symm, hcsE.d12.symm, hcsE.d13.symm, hcsE.d14.symm, hcsE.d15.symm]
      refine AtomSep.pure_sepConj_intro_left hcs_final ?_
      sep_frame

end LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw
