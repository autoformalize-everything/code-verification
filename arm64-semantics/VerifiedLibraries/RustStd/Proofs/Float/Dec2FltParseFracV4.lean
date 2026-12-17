/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseTailV4
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimalSound
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseFracScalarV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## Standalone BitVec & Pure Helpers (No Inline `bv_omega` Inside WP Proofs) -/

/-! ## Phase 2: SWAR 8-Byte Fractional Loop (Blocks 40–45 -> Block 46/47) -/

private theorem list_len8_exists {α : Type} {xs : List α} (h : xs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, xs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · cases rest with
    | nil => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
    | cons _ _ => simp at h

private theorem pds_swar_bne_false (x : BitVec 64) (h : x = 0#64) : (x != 0#64) = false := by
  rw [h]; rfl

private theorem pds_swar_bne_true (x : BitVec 64) (h : x ≠ 0#64) : (x != 0#64) = true := by
  rw [bne, beq_false_of_ne h]; rfl

private theorem pds_blk42_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (w p0 p1 p2 p3 p4 c1 c2 c3 p7 p8 p9 p10 p11 : BitVec 64) :
    let env := evalPureOps sym ab tls
      [(CorePureOp.bin BinOp.add W.w64, [0, 7]),
       (CorePureOp.bin BinOp.add W.w64, [1, 7]),
       (CorePureOp.bin BinOp.or W.w64, [1, 0]),
       (CorePureOp.const W.w64 c3, []),
       (CorePureOp.bin BinOp.and W.w64, [1, 0]),
       (CorePureOp.const W.w64 0#64, []),
       (CorePureOp.cmp CmpPred.ne W.w64, [1, 0])]
      (.int .w64 w :: [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 c1, .int .w64 c2, .int .w64 p7, .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11].reverse)
    (envGet env 0).asBool = ((((w + c1) ||| (w + c2)) &&& c3) != 0#64) ∧
    envGetList env [19, 18, 17, 16, 11, 10, 9, 8] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3,
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11] ∧
    envGetList env [19, 18, 17, 16, 15, 14, 13, 12, 5, 11, 10, 9, 8] =
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 c1, .int .w64 c2, .int .w64 p7, .int .w64 (w + c2),
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11] := ⟨rfl, rfl, rfl⟩

private theorem pds_blk43_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p0 p1 p2 p3 p4 c1 c2 p7 w2 p8 p9 p10 p11 : BitVec 64) :
    let env := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 0x300#64, []),
       (CorePureOp.cmp CmpPred.ugt W.w64, [13, 0])]
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 c1, .int .w64 c2, .int .w64 p7, .int .w64 w2,
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11].reverse
    (envGet env 0).asBool = BitVec.ult 0x300#64 p0 ∧
    envGetList env [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] =
      [.int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 c1, .int .w64 c2, .int .w64 p7, .int .w64 w2,
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11] := ⟨rfl, rfl⟩

private theorem pds_blk44_step (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (p1 p2 p3 p4 c1 c2 p7 w2 p8 p9 p10 p11 : BitVec 64) :
    let e1 := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.sub W.w64, [12, 0]),
       (CorePureOp.bin BinOp.add W.w64, [7, 10])]
      [.int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 c1, .int .w64 c2, .int .w64 p7, .int .w64 w2,
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11].reverse
    let e2 := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.add W.w64, [13, 0]),
       (CorePureOp.const W.w64 7#64, []),
       (CorePureOp.allocaAddr 0 0, [])] e1
    let e3 := evalPureOps sym ab tls
      [(CorePureOp.const W.w64 8#64, []),
       (CorePureOp.bin BinOp.add W.w64, [16, 0]),
       (CorePureOp.cmp CmpPred.ugt W.w64, [7, 3])] e2
    (envGet e1 0).as64 = p7 + p4 ∧
    envGet e1 7 = .int .w64 w2 ∧
    (envGet e2 0).as64 = ab 0 + BitVec.ofInt 64 0 ∧
    envGet e2 15 = .int .w64 p4 ∧
    (envGet e3 0).asBool = BitVec.ult 7#64 (p1 - 8#64) ∧
    envGetList e3 [8, 20, 5, 1, 17, 16, 15, 13, 12, 11, 10] =
      [.int .w64 (p1 - 8#64), .int .w64 p2, .int .w64 (p3 + 8#64), .int .w64 (p4 + 8#64),
       .int .w64 c1, .int .w64 c2, .int .w64 p7,
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11] ∧
    envGetList e3 [8, 20, 5, 1, 13, 12, 11, 10] =
      [.int .w64 (p1 - 8#64), .int .w64 p2, .int .w64 (p3 + 8#64), .int .w64 (p4 + 8#64),
       .int .w64 p8, .int .w64 p9, .int .w64 p10, .int .w64 p11] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pds_blk41_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (afterDotLen : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64) :
    ∀ (fuel : Nat) (leadBs mantPre cur : List (BitVec 8)) (preDigs : List Nat)
      (off : Nat) (buf : List (BitVec 8)),
      cur.length ≤ fuel * 8 + 7 →
      8 ≤ cur.length →
      preDigs.length ≤ bs.length →
      FracMantInv bs leadBs mantPre cur preDigs off afterDotLen →
      PdsBufMatches buf preDigs →
      FracPost sretPtr slicePtr dq bs preDigs cur afterDotLen ab post →
      (PdsLocalState (ab 0) (BitVec.ofNat 64 preDigs.length) buf 0#32 0#8 ∗
       ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          41 [.int .w64 (BitVec.ofNat 64 cur.length),
              .int .w64 (BitVec.ofNat 64 afterDotLen),
              .int .w64 (slicePtr + BitVec.ofNat 64 off),
              .int .w64 (BitVec.ofNat 64 preDigs.length + 8#64),
              .int .w64 0x4646464646464646#64,
              .int .w64 0xcfcfcfcfcfcfcfd0#64,
              .int .w64 (ab 0),
              .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 slicePtr, .int .w64 (ab 0)] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hfuel h8; omega
  | succ fuel' ih =>
    intro leadBs mantPre cur preDigs off buf hfuel h8 hpre_le hinv hbuf hPost
    have hcur_ne : cur ≠ [] := by cases cur with | nil => simp at h8 | cons _ _ => simp
    have hpre8_lt : preDigs.length + 8 < 2 ^ 64 := by omega
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 41 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pds_bv64_add8_sub8, pds_bv64_add_ofNat_8, pds_bv64_ge768_iff (preDigs.length + 8) hpre8_lt]
    by_cases hge768 : 768 ≤ preDigs.length + 8
    · simp only [hge768, decide_true, ↓reduceIte]
      exact pds_blk47_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
        leadBs mantPre cur preDigs off afterDotLen buf (BitVec.ofNat 64 preDigs.length)
        hcur_ne hpre_le hinv hbuf hbs_lt hsret_va hloc_va hPost
    · simp only [hge768, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 42: load 8 bytes at slicePtr + off and SWAR-test
      have hchunk_len : (cur.take 8).length = 8 := List.length_take_of_le h8
      rcases list_len8_exists hchunk_len with ⟨b0, b1, b2, b3, b4, b5, b6, b7, hch⟩
      have hcur_split : cur = [b0, b1, b2, b3, b4, b5, b6, b7] ++ cur.drop 8 := by
        rw [← hch, List.take_append_drop]
      have hslice_eq : (bs.drop off).take 8 = [b0, b1, b2, b3, b4, b5, b6, b7] := by
        rw [hinv.hdrop, hch]
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 42 _ _ _ _ rfl _ ?_
      refine Entails.trans (by sep_perm)
        (wpOps_load_u64_raw_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval)
          (by have := hinv.hoff; omega) ?_)
      rw [hslice_eq]
      generalize hw : Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 = w
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased
      have h42 := pds_blk42_step envCtx.symAddr ab cfg.tlsBase w
        (BitVec.ofNat 64 preDigs.length) (BitVec.ofNat 64 cur.length) (BitVec.ofNat 64 afterDotLen)
        (slicePtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 (preDigs.length + 8))
        0x4646464646464646#64 0xcfcfcfcfcfcfcfd0#64 0x8080808080808080#64
        (ab 0) sretPtr (BitVec.ofNat 64 bs.length) slicePtr (ab 0)
      simp only [h42.1, h42.2.1, h42.2.2]
      have hswar_iff := swar8_all_digits_iff b0 b1 b2 b3 b4 b5 b6 b7
      dsimp only at hswar_iff; rw [hw] at hswar_iff
      by_cases hall8 : isAsciiDigitB b0 = true ∧ isAsciiDigitB b1 = true ∧ isAsciiDigitB b2 = true ∧
          isAsciiDigitB b3 = true ∧ isAsciiDigitB b4 = true ∧ isAsciiDigitB b5 = true ∧
          isAsciiDigitB b6 = true ∧ isAsciiDigitB b7 = true
      · refine entails_ite_false (pds_swar_bne_false _ (hswar_iff.mpr hall8)) ?_
        -- Block 43: check preDigs.length > 768 (false!) -> Block 44
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 43 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased
        have h43 := pds_blk43_step envCtx.symAddr ab cfg.tlsBase
          (BitVec.ofNat 64 preDigs.length) (BitVec.ofNat 64 cur.length) (BitVec.ofNat 64 afterDotLen)
          (slicePtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 (preDigs.length + 8))
          0x4646464646464646#64 0xcfcfcfcfcfcfcfd0#64 (ab 0) (w + 0xcfcfcfcfcfcfcfd0#64)
          sretPtr (BitVec.ofNat 64 bs.length) slicePtr (ab 0)
        simp only [h43.1, h43.2]
        rw [pds_bv64_gt768_iff preDigs.length (by omega)]
        have hnot_gt768 : ¬(768 < preDigs.length) := by omega
        simp only [hnot_gt768, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 44: store 8 digit bytes at ab 0 + 8 + preDigs.length and update len := preDigs.length + 8
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 44 _ _ _ _ rfl _ ?_
        have h44 := pds_blk44_step envCtx.symAddr ab cfg.tlsBase
          (BitVec.ofNat 64 cur.length) (BitVec.ofNat 64 afterDotLen)
          (slicePtr + BitVec.ofNat 64 off) (BitVec.ofNat 64 (preDigs.length + 8))
          0x4646464646464646#64 0xcfcfcfcfcfcfcfd0#64 (ab 0) (w + 0xcfcfcfcfcfcfcfd0#64)
          sretPtr (BitVec.ofNat 64 bs.length) slicePtr (ab 0)
        refine wpOps_skipPure_direct rfl ?_
        unfold PdsLocalState
        refine Entails.trans (by sep_perm)
          (wpOps_store_u64_at_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 8#64) buf preDigs.length
            (w + 0xcfcfcfcfcfcfcfd0#64)
            (by rw [h44.1, ← pds_bv64_add_ofNat_8, pds_bv64_add8_add])
            h44.2.1 (by rw [hbuf.1]; omega) ?_)
        refine wpOps_skipPure_direct rfl ?_
        refine Entails.trans (by sep_perm)
          (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) (BitVec.ofNat 64 preDigs.length)
            (BitVec.ofNat 64 (preDigs.length + 8))
            (by rw [h44.2.2.1, pds_bv64_add_ofInt0])
            h44.2.2.2.1 ?_)
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased
        simp only [h44.2.2.2.2.1, h44.2.2.2.2.2.1, h44.2.2.2.2.2.2]
        rcases hall8 with ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩
        have hchunk_digs : ∀ b ∈ ([b0, b1, b2, b3, b4, b5, b6, b7] : List (BitVec 8)), isAsciiDigitB b = true := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have hle8 : Arm64.leBytes64 (w + 0xcfcfcfcfcfcfcfd0#64) =
            [b0, b1, b2, b3, b4, b5, b6, b7].map (fun (b : BitVec 8) => BitVec.ofNat 8 (b.toNat - 0x30)) := by
          rw [← hw]; exact swar8_sub30_leBytes64 b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 d4 d5 d6 d7
        rw [hle8]
        let buf' := buf.take preDigs.length ++
          [b0, b1, b2, b3, b4, b5, b6, b7].map (fun (b : BitVec 8) => BitVec.ofNat 8 (b.toNat - 0x30)) ++
          buf.drop (preDigs.length + 8)
        let preDigs' := preDigs ++ [b0, b1, b2, b3, b4, b5, b6, b7].map (fun (b : BitVec 8) => b.toNat - 0x30)
        have hbuf' : PdsBufMatches buf' preDigs' :=
          pdsBufMatches_append8_lt [b0, b1, b2, b3, b4, b5, b6, b7] hbuf rfl (by omega)
        have hpreDigs'_len : preDigs'.length = preDigs.length + 8 := by simp [preDigs']
        have hinv_split : FracMantInv bs leadBs mantPre
            ([b0, b1, b2, b3, b4, b5, b6, b7] ++ cur.drop 8) preDigs off afterDotLen := by
          rwa [← hcur_split]
        rcases fracMantInv_append8 hinv_split rfl hchunk_digs with ⟨leadBs', mantPre', hinv'⟩
        have hPost' : FracPost sretPtr slicePtr dq bs preDigs' (cur.drop 8) afterDotLen ab post := by
          dsimp only [FracPost] at hPost ⊢
          have hsp : spanBytes isAsciiDigitB cur =
              ([b0, b1, b2, b3, b4, b5, b6, b7] ++ (spanBytes isAsciiDigitB (cur.drop 8)).1,
               (spanBytes isAsciiDigitB (cur.drop 8)).2) := by
            rw [hcur_split]; exact spanBytes_append_prefix isAsciiDigitB hchunk_digs
          rw [hsp, List.map_append, ← List.append_assoc] at hPost
          exact hPost
        rw [pds_bv64_sub_of_le h8 (by have := hinv.hoff; omega),
            pds_bv64_add_ofNat_add8,
            show cur.length - 8 = (cur.drop 8).length by simp,
            pds_bv64_gt7_iff (cur.drop 8).length (by have := hinv'.hoff; omega),
            ← hpreDigs'_len]
        have hpre'_le : preDigs'.length ≤ bs.length := by
          have hdig_le : ∀ xs : List (BitVec 8), (digitsIgnoringDot xs).length ≤ xs.length := by
            intro xs; induction xs with
            | nil => exact Nat.le_refl 0
            | cons x xs ih =>
              unfold digitsIgnoringDot; cases (x == 0x2e#8) <;> simp [List.length_cons] <;> omega
          have h1 : preDigs'.length ≤ mantPre'.length := by
            dsimp only [preDigs']; rw [← hinv'.hdigs]; exact hdig_le mantPre'
          have h2 := congrArg List.length hinv'.htake
          have h3 := hinv'.hoff
          rw [List.length_take_of_le (by omega), List.length_append] at h2
          omega
        refine Entails.trans (by unfold PdsLocalState; dsimp only [buf']; rw [hpreDigs'_len]; sep_perm : _ ⊢
          PdsLocalState (ab 0) (BitVec.ofNat 64 preDigs'.length) buf' 0#32 0#8 ∗
          ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
        by_cases hgt7 : 7 < (cur.drop 8).length
        · simp only [hgt7, decide_true, ↓reduceIte]
          exact ih leadBs' mantPre' (cur.drop 8) preDigs' (off + 8) buf'
            (by simp; omega) (by omega) hpre'_le hinv' hbuf' hPost'
        · simp only [hgt7, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- Block 45 -> Block 46
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 45 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          rw [pds_bv64_add8_sub8]
          exact pds_blk46_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            leadBs' mantPre' (cur.drop 8) preDigs' (off + 8) afterDotLen buf'
            hpre'_le hinv' hbuf' hbs_lt hsret_va hloc_va hPost'
      · refine entails_ite_true (pds_swar_bne_true _ (fun h => hall8 (hswar_iff.mp h))) ?_
        refine Entails.trans (by sep_perm)
          (pds_blk47_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            leadBs mantPre cur preDigs off afterDotLen buf (BitVec.ofNat 64 preDigs.length)
            hcur_ne hpre_le hinv hbuf hbs_lt hsret_va hloc_va hPost)

/-- Block 40: initialize SWAR constants and enter `pds_blk41_wp` (requires `8 ≤ cur.length`). -/
theorem pds_blk40_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (leadBs mantPre cur : List (BitVec 8)) (preDigs : List Nat)
    (off afterDotLen : Nat) (buf : List (BitVec 8))
    (h8 : 8 ≤ cur.length)
    (hpre_le : preDigs.length ≤ bs.length)
    (hinv : FracMantInv bs leadBs mantPre cur preDigs off afterDotLen)
    (hbuf : PdsBufMatches buf preDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : FracPost sretPtr slicePtr dq bs preDigs cur afterDotLen ab post) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 preDigs.length) buf 0#32 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        40 [.int .w64 (BitVec.ofNat 64 preDigs.length),
            .int .w64 (BitVec.ofNat 64 cur.length),
            .int .w64 (BitVec.ofNat 64 afterDotLen),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 slicePtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 40 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
  rw [pds_bv64_insertBits_swarCF, pds_bv64_add_ofInt0]
  exact pds_blk41_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
    afterDotLen hbs_lt hsret_va hloc_va cur.length leadBs mantPre cur preDigs off buf
    (by omega) h8 hpre_le hinv hbuf hPost

/-! ## Phase 3: Fractional Leading-Zero Loop (Blocks 17–21, 38–39 -> Block 40/46/57) -/

private theorem pds_blk19_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (afterDotLen : Nat) (buf : List (BitVec 8))
    (hbuf : PdsBufMatches buf [])
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64) :
    ∀ (cur : List (BitVec 8)) (off : Nat),
      cur ≠ [] →
      off + cur.length = bs.length →
      bs.drop off = cur →
      cur.length ≤ afterDotLen →
      (let (_, afterZFrac) := spanBytes (· == 0x30#8) cur
       FracPost sretPtr slicePtr dq bs [] afterZFrac afterDotLen ab post) →
      (PdsLocalState (ab 0) 0#64 buf 0#32 0#8 ∗
       ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          19 [.int .w64 (BitVec.ofNat 64 cur.length),
              .int .w64 (BitVec.ofNat 64 afterDotLen),
              .int .w64 (slicePtr + BitVec.ofNat 64 off),
              .int .w64 (slicePtr + BitVec.ofNat 64 bs.length),
              .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 slicePtr, .int .w64 (ab 0)] := by
  intro cur
  induction cur with
  | nil => intro _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro off _ hoff hdrop hle_ad hPost
    have hoff_lt : off < bs.length := by simp at hoff; omega
    have hget : bs.getD off 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 19 _ _ _ _ rfl _ ?_
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hz_iff : (BitVec.zeroExtend 32 b == 48#32) = (b == 0x30#8) :=
      pds_bv8_zext32_eq_iff b 0x30#8
    simp only [bne, hz_iff]
    cases hz : (b == 0x30#8)
    · simp only [Bool.not_false, ↓reduceIte]
      -- Block 39: dispatch cur.length < 8 -> Block 46 else Block 40
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 39 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pds_bv64_lt8_iff (b :: rest).length (by omega)]
      have hinv : FracMantInv bs (bs.take off) [] (b :: rest) [] off afterDotLen :=
        ⟨by simp, hdrop, hoff, hle_ad, rfl, (fun _ h => nomatch h), (fun h => absurd rfl h),
         (fun _ _ => by simp; exact ne_of_beq_false hz)⟩
      have hPost' : FracPost sretPtr slicePtr dq bs [] (b :: rest) afterDotLen ab post := by
        have hsp : spanBytes (· == 0x30#8) (b :: rest) = ([], b :: rest) := by
          conv => lhs; unfold spanBytes
          simp only [hz, Bool.false_eq_true, ↓reduceIte]
        simpa [hsp] using hPost
      by_cases hlt8 : (b :: rest).length < 8
      · simp only [hlt8, decide_true, ↓reduceIte]
        refine Entails.trans (by sep_perm)
          (pds_blk46_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            (bs.take off) [] (b :: rest) [] off afterDotLen buf (by simp) hinv hbuf
            hbs_lt hsret_va hloc_va hPost')
      · simp only [hlt8, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm)
          (pds_blk40_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            (bs.take off) [] (b :: rest) [] off afterDotLen buf (by omega) (by simp) hinv hbuf
            hbs_lt hsret_va hloc_va hPost')
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 20: check cur.length ≠ 1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 20 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hlen_lt : (b :: rest).length < 2 ^ 64 := by omega
      have hne1 : (!(BitVec.ofNat 64 (b :: rest).length == 1#64)) = decide (rest ≠ []) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            pds_bv64_eq_iff hlen_lt (by decide)]
        cases rest <;> simp
      simp only [bne, hne1]
      cases hrest : rest with
      | nil =>
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 21 -> Block 57
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 21 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have hlen_lt0 : (b :: ([] : List (BitVec 8))).length < 2 ^ 64 := by simp
        rw [pds_bv64_sub1_of_pos (by simp) hlen_lt0, show (b :: ([] : List (BitVec 8))).length - 1 = 0 by simp,
            BitVec.zero_or]
        rw [hrest] at hPost
        simp only [spanBytes, hz, ↓reduceIte] at hPost
        dsimp only [FracPost] at hPost
        simp only [spanBytes, List.map_nil, List.append_nil] at hPost
        refine Entails.trans (by sep_perm)
          (pds_blk57_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            [] [] afterDotLen bs.length buf (by simp) (by simp)
            (fun h => absurd rfl h) (by simp) (by simp) hbuf hbs_lt hsret_va hloc_va hPost)
      | cons b2 r2 =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte]
        have hlen_lt' : (b :: b2 :: r2).length < 2 ^ 64 := by rw [← hrest]; exact hlen_lt
        rw [pds_bv64_sub1_of_pos (by simp) hlen_lt', pds_bv64_add_ofNat_succ,
            show (b :: b2 :: r2).length - 1 = (b2 :: r2).length by simp]
        have hdrop1 : bs.drop (off + 1) = b2 :: r2 := by
          rw [← List.drop_drop, hdrop, hrest]; rfl
        rw [hrest] at hPost
        have hPost1 : (let (_, afterZFrac) := spanBytes (· == 0x30#8) (b2 :: r2)
            FracPost sretPtr slicePtr dq bs [] afterZFrac afterDotLen ab post) := by
          simpa [spanBytes, hz] using hPost
        rw [← hrest] at hdrop1 hPost1 ⊢
        refine Entails.trans (by sep_perm)
          (ih (off + 1) (by rw [hrest]; simp) (by simp at hoff; omega) hdrop1
            (by simp at hle_ad; omega) hPost1)

/-- Block 17: after `'.'` when `intDigs = []` -> Block 38 -> 57 (if empty) else Block 18 -> 19. -/
theorem pds_blk17_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (afterDot : List (BitVec 8)) (dotOff : Nat) (buf : List (BitVec 8))
    (hdot_off : dotOff + 1 + afterDot.length = bs.length)
    (hdrop_ad : bs.drop (dotOff + 1) = afterDot)
    (hbuf : PdsBufMatches buf [])
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : let (_, afterZFrac) := spanBytes (· == 0x30#8) afterDot
             FracPost sretPtr slicePtr dq bs [] afterZFrac afterDot.length ab post) :
    (PdsLocalState (ab 0) 0#64 buf 0#32 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        17 [.int .w64 (BitVec.ofNat 64 (afterDot.length + 1)),
            .int .w64 (BitVec.ofNat 64 afterDot.length),
            .int .w64 (slicePtr + BitVec.ofNat 64 (dotOff + 1)),
            .int .w64 (slicePtr + BitVec.ofNat 64 dotOff),
            .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 slicePtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 17 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pds_bv64_eq_iff (by omega) (by decide)]
  cases had : afterDot with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte]
    -- Block 38 -> Block 57
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 38 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [had] at hPost hdot_off hdrop_ad
    dsimp only [FracPost] at hPost
    simp only [spanBytes, List.map_nil, List.append_nil, List.length_nil] at hPost
    exact pds_blk57_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      [] [] 0 (dotOff + 1) buf (by simp) (by simp)
      (fun h => absurd rfl h) (by simpa using hdot_off) hdrop_ad hbuf hbs_lt hsret_va hloc_va hPost
  | cons b r =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 18 -> Block 19
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 18 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [BitVec.zero_or, BitVec.add_assoc, ← BitVec.ofNat_add,
        show dotOff + (r.length + 1 + 1) = bs.length by rw [had] at hdot_off; simp at hdot_off; omega,
        ← List.length_cons (a := b), ← had]
    exact pds_blk19_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      afterDot.length buf hbuf hbs_lt hsret_va hloc_va afterDot (dotOff + 1)
      (by rw [had]; simp) hdot_off hdrop_ad (Nat.le_refl _) hPost


end VerifiedLibraries.RustStd
