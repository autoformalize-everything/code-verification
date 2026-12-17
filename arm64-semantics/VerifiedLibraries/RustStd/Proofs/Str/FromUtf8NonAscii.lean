/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure
public import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8V4
public import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Base

import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# `core::str::converts::from_utf8` Multi-Byte Dispatch (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8NonAscii`)

V4 `wpBlockTerm` verification of the non-ASCII lead-byte dispatch (`blk 14`, `+0x090`) of
`Str.FromUtf8V4.fromUtf8_l2` across 2-, 3-, and 4-byte UTF-8 sequences using the certified
`.rodata` `UTF8_CHAR_WIDTH` table (`lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure
open AtomSep.ObjLink
open AtomSep.ABI.Rust
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Str.FromUtf8V4

/-! ## 1. Private `BitVec 8` Checkers (1-Line `decide +kernel` over 256 Bytes) -/

private theorem wpBlockTerm_step_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (bid : BlockId) (blk : V4Block) (args : List Val)
    (hBlk : fn.blocks[bid]? = some blk) (P : SepProp)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env => wpTerm arm64V4Arch .erased envCtx bid
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env)) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hCont

private theorem wpOps_skipPure
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hRest : (ProofLib.V4.Tactics.stepPurePrefix (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) ops env).2 = rest)
    (hCont : ∀ env', env' = (ProofLib.V4.Tactics.stepPurePrefix (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) ops env).1 →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  rw [hRest]
  exact hCont _ rfl

private theorem wpOps_cons_load_ro_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : Nat)
    (slice : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = ptr + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hSlice : readSlice bs off w.bytes = slice)
    (hRest : (ptsTo ptr dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w slice :: env) k) :
    (ptsTo ptr dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (shallow_ptsTo_noWrap (addr := ptr) (dq := dq) (bs := bs))) ?_
  refine Entails.trans (by sep_perm : (⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq bs) ∗ F ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo ptr dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleImmut dq ptr bs
  rw [← memStateSingleImmut_interp_eq dq ptr bs]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := off)
    rfl hNoWrap (memStateSingleImmut_wellSized dq ptr bs) hAddr hBnd ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal w ⟨0, off, w.bytes⟩ = Val.decodeLE w slice := by
    simp only [st, MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
      List.getElem?_cons_zero]
    rw [← hSlice]; rfl
  rw [hVal]
  exact hRest

local macro "v4_eval " h:ident : tactic =>
  `(tactic| (
    simp only [ProofLib.V4.Tactics.stepPurePrefix, evalCorePureOp, evalBinOp, evalCmpPred, evalUnOp,
      envGetList, envGet, argAt, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD, Val.asInt, Val.as64, Val.asBool,
      W.bits, ↓reduceDIte, dite_true] at $h:ident))

local macro "v4_term_simp" : tactic =>
  `(tactic| (
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD, Val.asBool]))

private theorem bv8_sext32_and_ff64 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 0xff#64 = BitVec.ofNat 64 b.toNat := by
  have h : ∀ c : BitVec 8,
      BitVec.zeroExtend 64 (BitVec.signExtend 32 c) &&& 0xff#64 = BitVec.ofNat 64 c.toNat := by
    decide +kernel
  exact h b

private theorem bv8_sext32_trunc_and_ff32_zext64 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.signExtend 32 b)) &&& 0xff#32) =
      BitVec.zeroExtend 64 b := by
  have h : ∀ c : BitVec 8,
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.signExtend 32 c)) &&& 0xff#32) =
        BitVec.zeroExtend 64 c := by
    decide +kernel
  exact h b

private theorem bv8_trunc32_zext64 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  have h : ∀ c : BitVec 8,
      BitVec.truncate 32 (BitVec.zeroExtend 64 c) = BitVec.zeroExtend 32 c := by
    decide +kernel
  exact h b

private theorem bv8_sxtb32_shift (b : BitVec 8) :
    (BitVec.zeroExtend 32 b <<< ((0x18#32).toNat % 32)).sshiftRight ((0x18#32).toNat % 32) =
      BitVec.signExtend 32 b := by
  have h : ∀ c : BitVec 8,
      (BitVec.zeroExtend 32 c <<< ((0x18#32).toNat % 32)).sshiftRight ((0x18#32).toNat % 32) =
        BitVec.signExtend 32 c := by
    decide +kernel
  exact h b

private theorem bv8_trunc32_zext64_sext32 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.signExtend 32 b)) =
      BitVec.signExtend 32 b := by
  have h : ∀ c : BitVec 8,
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.signExtend 32 c)) =
        BitVec.signExtend 32 c := by
    decide +kernel
  exact h b

private theorem bv8_cmn61_gt_iff (b : BitVec 8) :
    let x := b.signExtend 32
    let s := x + 0x61#32
    ((s != 0#32) && !((s.slt 0#32) != evalOvfPred .addS .w32 x 0x61#32)) =
      !(Pure.isCont b && b ≤ 0x9f#8) := by
  have h : ∀ c : BitVec 8,
      let x := c.signExtend 32
      let s := x + 0x61#32
      ((s != 0#32) && !((s.slt 0#32) != evalOvfPred .addS .w32 x 0x61#32)) =
        !(Pure.isCont c && c ≤ 0x9f#8) := by decide +kernel
  exact h b

private theorem bv8_cmn71_gt_iff (b : BitVec 8) :
    let x := b.signExtend 32
    let s := x + 0x71#32
    ((s != 0#32) && !((s.slt 0#32) != evalOvfPred .addS .w32 x 0x71#32)) =
      !(Pure.isCont b && b ≤ 0x8f#8) := by
  have h : ∀ c : BitVec 8,
      let x := c.signExtend 32
      let s := x + 0x71#32
      ((s != 0#32) && !((s.slt 0#32) != evalOvfPred .addS .w32 x 0x71#32)) =
        !(Pure.isCont c && c ≤ 0x8f#8) := by decide +kernel
  exact h b

private theorem bv8_e0_cont_iff (b : BitVec 8) :
    ((BitVec.zeroExtend 32 b &&& 0xe0#32) == 0xa0#32) = (0xa0#8 ≤ b && Pure.isCont b) := by
  have h : ∀ c : BitVec 8,
      ((BitVec.zeroExtend 32 c &&& 0xe0#32) == 0xa0#32) = (0xa0#8 ≤ c && Pure.isCont c) := by
    decide +kernel
  exact h b

private theorem bv8_f0_cont_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b - 0x90#32).ult 0x30#32 = (0x90#8 ≤ b && Pure.isCont b) := by
  have h : ∀ c : BitVec 8,
      (BitVec.zeroExtend 32 c - 0x90#32).ult 0x30#32 = (0x90#8 ≤ c && Pure.isCont c) := by
    decide +kernel
  exact h b

private theorem bv8_eq_const32 (b : BitVec 8) (k : BitVec 8) :
    (BitVec.zeroExtend 32 b == BitVec.zeroExtend 32 k) = (b == k) := by
  have h : ∀ c d : BitVec 8,
      (BitVec.zeroExtend 32 c == BitVec.zeroExtend 32 d) = (c == d) := by
    decide +kernel
  exact h b k

private theorem bv8_ne_const32 (b : BitVec 8) (k : BitVec 8) :
    (BitVec.zeroExtend 32 b != BitVec.zeroExtend 32 k) = (b != k) := by
  have h : ∀ c d : BitVec 8,
      (BitVec.zeroExtend 32 c != BitVec.zeroExtend 32 d) = (c != d) := by
    decide +kernel
  exact h b k

private theorem bv8_width3_e1_ec_or_ee_ef (b : BitVec 8)
    (hw : Pure.expectedUtf8Width b.toNat = 3)
    (hne_e0 : b ≠ 0xe0#8) (hne_ed : b ≠ 0xed#8) :
    ((0xc#32).ule (BitVec.zeroExtend 32 b - 0xe1#32) = false) ∨
    ((0xc#32).ule (BitVec.zeroExtend 32 b - 0xe1#32) = true ∧
     ((BitVec.zeroExtend 32 b &&& 0xfe#32) != 0xee#32) = false) := by
  have h : ∀ c : BitVec 8,
      Pure.expectedUtf8Width c.toNat = 3 → c ≠ 0xe0#8 → c ≠ 0xed#8 →
      ((0xc#32).ule (BitVec.zeroExtend 32 c - 0xe1#32) = false) ∨
      ((0xc#32).ule (BitVec.zeroExtend 32 c - 0xe1#32) = true ∧
       ((BitVec.zeroExtend 32 c &&& 0xfe#32) != 0xee#32) = false) := by
    decide +kernel
  exact h b hw hne_e0 hne_ed

private theorem bv8_width4_f1_f3 (b : BitVec 8)
    (hw : Pure.expectedUtf8Width b.toNat = 4)
    (hne_f0 : b ≠ 0xf0#8) (hne_f4 : b ≠ 0xf4#8) :
    (0x2#32).ult (BitVec.zeroExtend 32 b - 0xf1#32) = false := by
  have h : ∀ c : BitVec 8,
      Pure.expectedUtf8Width c.toNat = 4 → c ≠ 0xf0#8 → c ≠ 0xf4#8 →
      (0x2#32).ult (BitVec.zeroExtend 32 c - 0xf1#32) = false := by
    decide +kernel
  exact h b hw hne_f0 hne_f4

private theorem bv8_not_le_7f_of_sign (b : BitVec 8) (hs : b.getLsbD 7 = true) :
    ¬ (b ≤ 0x7f#8) := by
  have h : ∀ c : BitVec 8, c.getLsbD 7 = true → ¬ (c ≤ 0x7f#8) := by decide +kernel
  exact h b hs

private theorem bv8_width_eq0_of_non_ascii_ne (b : BitVec 8) (hs : b.getLsbD 7 = true)
    (h4 : Pure.expectedUtf8Width b.toNat ≠ 4)
    (h3 : Pure.expectedUtf8Width b.toNat ≠ 3)
    (h2 : Pure.expectedUtf8Width b.toNat ≠ 2) :
    Pure.expectedUtf8Width b.toNat = 0 := by
  have h : ∀ c : BitVec 8, c.getLsbD 7 = true →
      Pure.expectedUtf8Width c.toNat ≠ 4 →
      Pure.expectedUtf8Width c.toNat ≠ 3 →
      Pure.expectedUtf8Width c.toNat ≠ 2 →
      Pure.expectedUtf8Width c.toNat = 0 := by decide +kernel
  exact h b hs h4 h3 h2

private theorem widthByte_eq (b : BitVec 8) :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes[b.toNat]'(by
      rw [utf8WidthTab_length]; exact b.isLt) =
      BitVec.ofNat 8 (Pure.expectedUtf8Width b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [utf8WidthTab_spec b]
  have hle : Pure.expectedUtf8Width b.toNat < 256 := by
    have hall : ∀ c : BitVec 8, Pure.expectedUtf8Width c.toNat < 256 := by decide +kernel
    exact hall b
  simp [Nat.mod_eq_of_lt hle]

private theorem width_zext32_eq_const (b : BitVec 8) (k : Nat) (hk : k < 256) :
    (BitVec.zeroExtend 32 (BitVec.ofNat 8 (Pure.expectedUtf8Width b.toNat)) == BitVec.ofNat 32 k) =
      decide (Pure.expectedUtf8Width b.toNat = k) := by
  have hle : Pure.expectedUtf8Width b.toNat < 256 := by
    have hall : ∀ c : BitVec 8, Pure.expectedUtf8Width c.toNat < 256 := by decide +kernel
    exact hall b
  by_cases h : Pure.expectedUtf8Width b.toNat = k
  · subst h
    have heq : BitVec.zeroExtend 32 (BitVec.ofNat 8 (Pure.expectedUtf8Width b.toNat)) =
        BitVec.ofNat 32 (Pure.expectedUtf8Width b.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp [heq]
  · have hne : BitVec.zeroExtend 32 (BitVec.ofNat 8 (Pure.expectedUtf8Width b.toNat)) ≠
        BitVec.ofNat 32 k := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
      omega
    simp [hne, h]

/-! ## 2. V4 Non-ASCII Dispatch (`blk 14`, `+0x090`) -/

/-- V4 verification of the non-ASCII lead-byte dispatch (`blk 14`, `+0x090`). -/
theorem fromUtf8_v4_blk14
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x10 x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hlen : inBytes.length < 2 ^ 63)
    (hidx : idx < inBytes.length)
    (hsign : (inBytes[idx]'hidx).getLsbD 7 = true)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hnext : ∀ idxN : Nat, idx < idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 3
          (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length idxN)) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 14
        [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 inBytes.length), .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 x10, .int .w64 x11, .int .w64 tabAddr,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.signExtend 32 (inBytes[idx]'hidx)))] := by
  let b0 : BitVec 8 := inBytes[idx]'hidx
  have hnot_ascii : ¬ (b0 ≤ 0x7f#8) := bv8_not_le_7f_of_sign b0 hsign
  have hb0_lt : b0.toNat < 256 := b0.isLt
  have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- Step blk 14: look up width in UTF8_CHAR_WIDTH table and test width == 4
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [bv8_sext32_and_ff64 b0, bv8_sext32_trunc_and_ff32_zext64 b0] at henv1
  rw [henv1]
  have htab_focus :
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes =
      (ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 24)) := by
    dsimp only [fromUtf8V4Res]; sep_perm
  rw [htab_focus]
  refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ tabAddr .discarded
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes b0.toNat
    [lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes[b0.toNat]'(by
      rw [utf8WidthTab_length]; exact b0.isLt)]
    ?_ (by rw [utf8WidthTab_length]; simp [MemW.bytes]; omega)
    (utf8ReadSlice_one_getElem (by rw [utf8WidthTab_length]; exact b0.isLt)) ?_
  · rfl
  rw [← htab_focus, widthByte_eq b0, utf8_val_decode_w8]
  refine wpOps_skipPure rfl fun env2 henv2 => ?_
  v4_eval henv2
  rw [henv2]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  v4_term_simp
  rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, width_zext32_eq_const b0 4 (by decide)]
  by_cases hw4 : Pure.expectedUtf8Width b0.toNat = 4
  · -- ==== 4-byte sequence (blk 25) ====
    simp only [hw4, decide_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux]
    refine wpOps_skipPure rfl fun env3 henv3 => ?_
    v4_eval henv3; rw [henv3]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    rw [hadd1, utf8Bv64_ule_iff_nat (by omega) (by omega)]
    by_cases hge1 : inBytes.length ≤ idx + 1
    · simp only [hge1, decide_true, ↓reduceIte]
      have hdrop : inBytes.drop idx = [b0] := by
        rw [List.drop_eq_getElem_cons hidx, List.drop_eq_nil_of_le hge1]
      exact fromUtf8_v4_blk51 (Pure.utf8ErrProp_of_eof hidx (by omega) htk
        (by rw [hdrop]; exact Pure.isUtf8_singleton_non_ascii hnot_ascii))
    · simp only [hge1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hidx1 : idx + 1 < inBytes.length := by omega
      let b1 : BitVec 8 := inBytes[idx + 1]'hidx1
      have hdrop2 : ∀ tail : List (BitVec 8),
          inBytes.drop idx ++ tail = b0 :: b1 :: (inBytes.drop (idx + 2) ++ tail) := by
        intro tail
        rw [List.drop_eq_getElem_cons hidx, List.drop_eq_getElem_cons hidx1]; rfl
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env4 henv4 => ?_
      v4_eval henv4; rw [henv4]
      refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes (idx + 1)
        [b1] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx1) ?_
      · rfl
      rw [utf8_val_decode_w8]
      refine wpOps_skipPure rfl fun env5 henv5 => ?_
      v4_eval henv5; rw [henv5]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      v4_term_simp
      rw [bv8_trunc32_zext64 b0, show (0xf0#32 : BitVec 32) = BitVec.zeroExtend 32 0xf0#8 from rfl,
          bv8_eq_const32 b0 0xf0#8]
      by_cases hf0 : b0 = 0xf0#8
      · -- b0 = 0xf0 → blk 32
        simp only [hf0, beq_self_eq_true, ↓reduceIte]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        dsimp only [List.reverse, List.reverseAux]
        refine wpOps_skipPure rfl fun env6 henv6 => ?_
        v4_eval henv6; rw [henv6]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        v4_term_simp
        rw [bv8_trunc32_zext64 b1, bv8_f0_cont_iff b1]
        cases hok1 : (0x90#8 ≤ b1 && Pure.isCont b1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
          have herr : Pure.Utf8ErrProp inBytes idx := by
            apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
            rw [hdrop2 tail, Pure.isUtf8_width4_eq hw4]
            simp only [hf0, beq_self_eq_true, ↓reduceIte, hok1, Bool.false_and]
            cases inBytes.drop (idx + 2) ++ tail with
            | nil => rfl | cons _ tl => cases tl <;> rfl
          exact fromUtf8_v4_blk52 herr
        · simp only [↓reduceIte]
          exact fromUtf8_v4_blk39 hlen hidx1 htk
            (fun tail => by
              rw [hdrop2 tail, Pure.isUtf8_width4_eq hw4]
              simp only [hf0, beq_self_eq_true, ↓reduceIte, hok1, Bool.true_and]
              cases inBytes.drop (idx + 2) ++ tail with
              | nil => rfl | cons _ tl => cases tl <;> simp [Bool.and_assoc])
            (fun b2 b3 hc2 hc3 => by
              change Pure.isUtf8 [b0, b1, b2, b3] = true
              rw [Pure.isUtf8_width4_eq hw4]
              simp [hf0, hok1, hc2, hc3, Pure.isUtf8])
            hnext
      · -- b0 ≠ 0xf0 → blk 27 (sxtb b1, cmp b0, 0xf4)
        have hf0b : (b0 == 0xf0#8) = false := beq_false_of_ne hf0
        simp only [hf0b, Bool.false_eq_true, ↓reduceIte]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        dsimp only [List.reverse, List.reverseAux]
        refine wpOps_skipPure rfl fun env6 henv6 => ?_
        v4_eval henv6; rw [henv6]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        v4_term_simp
        rw [bv8_trunc32_zext64 b1, bv8_sxtb32_shift b1,
            bv8_trunc32_zext64 b0, show (0xf4#32 : BitVec 32) = BitVec.zeroExtend 32 0xf4#8 from rfl,
            bv8_ne_const32 b0 0xf4#8]
        by_cases hf4 : b0 = 0xf4#8
        · -- b0 = 0xf4 → blk 28
          simp only [hf4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine wpOps_skipPure rfl fun env7 henv7 => ?_
          v4_eval henv7; rw [henv7]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
          v4_term_simp
          rw [bv8_trunc32_zext64_sext32 b1, bv8_cmn71_gt_iff b1]
          cases hok1 : (Pure.isCont b1 && b1 ≤ 0x8f#8)
          · simp only [Bool.not_false, ↓reduceIte]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
            dsimp only [List.reverse, List.reverseAux]
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
            have herr : Pure.Utf8ErrProp inBytes idx := by
              apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
              rw [hdrop2 tail, Pure.isUtf8_width4_eq hw4]
              simp only [↓reduceIte, hf4, beq_self_eq_true,
                hok1]
              cases inBytes.drop (idx + 2) ++ tail with
              | nil => rfl | cons _ tl => cases tl <;> rfl
            exact fromUtf8_v4_blk52 herr
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact fromUtf8_v4_blk39 hlen hidx1 htk
              (fun tail => by
                rw [hdrop2 tail, Pure.isUtf8_width4_eq hw4]
                simp only [↓reduceIte, hf4, beq_self_eq_true,
                  hok1]
                cases inBytes.drop (idx + 2) ++ tail with
                | nil => rfl | cons _ tl => cases tl <;> simp [Bool.and_assoc])
              (fun b2 b3 hc2 hc3 => by
                change Pure.isUtf8 [b0, b1, b2, b3] = true
                rw [Pure.isUtf8_width4_eq hw4]
                simp [hf4, hok1, hc2, hc3, Pure.isUtf8])
              hnext
        · -- b0 ∈ 0xf1..0xf3 → blk 37 → blk 38
          have hf4b : (b0 == 0xf4#8) = false := beq_false_of_ne hf4
          have hf4ne : (b0 != 0xf4#8) = true := bne_iff_ne.mpr hf4
          simp only [hf4ne, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine wpOps_skipPure rfl fun env7 henv7 => ?_
          v4_eval henv7; rw [henv7]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
          v4_term_simp
          rw [bv8_trunc32_zext64 b0, bv8_width4_f1_f3 b0 hw4 hf0 hf4]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine wpOps_skipPure rfl fun env8 henv8 => ?_
          v4_eval henv8; rw [henv8]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
          v4_term_simp
          rw [bv8_trunc32_zext64_sext32 b1, utf8_cmn40_lt_iff b1]
          cases hc1 : Pure.isCont b1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have herr : Pure.Utf8ErrProp inBytes idx := by
              apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
              rw [hdrop2 tail, Pure.isUtf8_width4_eq hw4]
              simp only [hf0b, hf4b, Bool.false_eq_true, ↓reduceIte, hc1, Bool.false_and]
              cases inBytes.drop (idx + 2) ++ tail with
              | nil => rfl | cons _ tl => cases tl <;> rfl
            exact fromUtf8_v4_blk49 herr
          · simp only [↓reduceIte]
            exact fromUtf8_v4_blk39 hlen hidx1 htk
              (fun tail => by
                rw [hdrop2 tail, Pure.isUtf8_width4_eq hw4]
                simp only [hf0b, hf4b, Bool.false_eq_true, ↓reduceIte, hc1, Bool.true_and]
                cases inBytes.drop (idx + 2) ++ tail with
                | nil => rfl | cons _ tl => cases tl <;> simp [Bool.and_assoc])
              (fun b2 b3 hc2 hc3 => by
                change Pure.isUtf8 [b0, b1, b2, b3] = true
                rw [Pure.isUtf8_width4_eq hw4]
                simp [hf0b, hf4b, hc1, hc2, hc3, Pure.isUtf8])
              hnext
  · -- width ≠ 4 → blk 15 (test width == 3)
    simp only [hw4, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux]
    refine wpOps_skipPure rfl fun env3 henv3 => ?_
    v4_eval henv3; rw [henv3]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    rw [bv8_trunc32_zext64 (BitVec.ofNat 8 (Pure.expectedUtf8Width b0.toNat)),
        show (3#32 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
        width_zext32_eq_const b0 3 (by decide)]
    by_cases hw3 : Pure.expectedUtf8Width b0.toNat = 3
    · -- ==== 3-byte sequence (blk 20) ====
      simp only [hw3, decide_true, ↓reduceIte]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env4 henv4 => ?_
      v4_eval henv4; rw [henv4]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      v4_term_simp
      rw [hadd1, utf8Bv64_ule_iff_nat (by omega) (by omega)]
      by_cases hge1 : inBytes.length ≤ idx + 1
      · simp only [hge1, decide_true, ↓reduceIte]
        have hdrop : inBytes.drop idx = [b0] := by
          rw [List.drop_eq_getElem_cons hidx, List.drop_eq_nil_of_le hge1]
        exact fromUtf8_v4_blk51 (Pure.utf8ErrProp_of_eof hidx (by omega) htk
          (by rw [hdrop]; exact Pure.isUtf8_singleton_non_ascii hnot_ascii))
      · simp only [hge1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hidx1 : idx + 1 < inBytes.length := by omega
        let b1 : BitVec 8 := inBytes[idx + 1]'hidx1
        have hdrop2 : ∀ tail : List (BitVec 8),
            inBytes.drop idx ++ tail = b0 :: b1 :: (inBytes.drop (idx + 2) ++ tail) := by
          intro tail
          rw [List.drop_eq_getElem_cons hidx, List.drop_eq_getElem_cons hidx1]; rfl
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        dsimp only [List.reverse, List.reverseAux]
        refine wpOps_skipPure rfl fun env5 henv5 => ?_
        v4_eval henv5; rw [henv5]
        refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes (idx + 1)
          [b1] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx1) ?_
        · rfl
        rw [utf8_val_decode_w8]
        refine wpOps_skipPure rfl fun env6 henv6 => ?_
        v4_eval henv6; rw [henv6]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        v4_term_simp
        rw [bv8_trunc32_zext64 b0, show (0xe0#32 : BitVec 32) = BitVec.zeroExtend 32 0xe0#8 from rfl,
            bv8_eq_const32 b0 0xe0#8]
        by_cases he0 : b0 = 0xe0#8
        · -- b0 = 0xe0 → blk 30
          simp only [he0, beq_self_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine wpOps_skipPure rfl fun env7 henv7 => ?_
          v4_eval henv7; rw [henv7]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
          v4_term_simp
          rw [bv8_trunc32_zext64 b1, bv8_e0_cont_iff b1]
          cases hok1 : (0xa0#8 ≤ b1 && Pure.isCont b1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
            dsimp only [List.reverse, List.reverseAux]
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
            have herr : Pure.Utf8ErrProp inBytes idx := by
              apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
              rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
              simp only [he0, beq_self_eq_true, ↓reduceIte, hok1, Bool.false_and]
              cases inBytes.drop (idx + 2) ++ tail <;> rfl
            exact fromUtf8_v4_blk52 herr
          · simp only [↓reduceIte]
            exact fromUtf8_v4_blk46 hlen hidx1 htk
              (fun tail => by
                rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
                simp only [he0, beq_self_eq_true, ↓reduceIte, hok1, Bool.true_and]
                cases inBytes.drop (idx + 2) ++ tail <;> simp)
              (fun b2 hc2 => by
                change Pure.isUtf8 [b0, b1, b2] = true
                rw [Pure.isUtf8_width3_eq hw3]
                simp [he0, hok1, hc2, Pure.isUtf8])
              hnext
        · -- b0 ≠ 0xe0 → blk 22 (sxtb b1, cmp b0, 0xed)
          have he0b : (b0 == 0xe0#8) = false := beq_false_of_ne he0
          simp only [he0b, Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine wpOps_skipPure rfl fun env7 henv7 => ?_
          v4_eval henv7; rw [henv7]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
          v4_term_simp
          rw [bv8_trunc32_zext64 b1, bv8_sxtb32_shift b1,
              bv8_trunc32_zext64 b0, show (0xed#32 : BitVec 32) = BitVec.zeroExtend 32 0xed#8 from rfl,
              bv8_ne_const32 b0 0xed#8]
          by_cases hed : b0 = 0xed#8
          · -- b0 = 0xed → blk 23
            simp only [hed, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
            dsimp only [List.reverse, List.reverseAux]
            refine wpOps_skipPure rfl fun env8 henv8 => ?_
            v4_eval henv8; rw [henv8]
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
            v4_term_simp
            rw [bv8_trunc32_zext64_sext32 b1, bv8_cmn61_gt_iff b1]
            cases hok1 : (Pure.isCont b1 && b1 ≤ 0x9f#8)
            · simp only [Bool.not_false, ↓reduceIte]
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
              dsimp only [List.reverse, List.reverseAux]
              refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
              refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
              have herr : Pure.Utf8ErrProp inBytes idx := by
                apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
                rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
                simp only [↓reduceIte, hed, beq_self_eq_true,
                  hok1]
                cases inBytes.drop (idx + 2) ++ tail <;> rfl
              exact fromUtf8_v4_blk52 herr
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact fromUtf8_v4_blk46 hlen hidx1 htk
                (fun tail => by
                  rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
                  simp only [↓reduceIte, hed, beq_self_eq_true,
                    hok1]
                  cases inBytes.drop (idx + 2) ++ tail <;> simp)
                (fun b2 hc2 => by
                  change Pure.isUtf8 [b0, b1, b2] = true
                  rw [Pure.isUtf8_width3_eq hw3]
                  simp [hed, hok1, hc2, Pure.isUtf8])
                hnext
          · -- b0 ∈ 0xe1..0xec ∪ 0xee..0xef → blk 34
            have hedb : (b0 == 0xed#8) = false := beq_false_of_ne hed
            have hedne : (b0 != 0xed#8) = true := bne_iff_ne.mpr hed
            simp only [hedne, ↓reduceIte]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
            dsimp only [List.reverse, List.reverseAux]
            refine wpOps_skipPure rfl fun env8 henv8 => ?_
            v4_eval henv8; rw [henv8]
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
            v4_term_simp
            rw [bv8_trunc32_zext64 b0]
            rcases bv8_width3_e1_ec_or_ee_ef b0 hw3 he0 hed with h35 | ⟨h44, hee⟩
            · -- b0 ∈ 0xe1..0xec → blk 35
              rw [h35]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
              dsimp only [List.reverse, List.reverseAux]
              refine wpOps_skipPure rfl fun env9 henv9 => ?_
              v4_eval henv9; rw [henv9]
              refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
              refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
              v4_term_simp
              rw [bv8_trunc32_zext64_sext32 b1, utf8_cmn40_lt_iff b1]
              cases hc1 : Pure.isCont b1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
                dsimp only [List.reverse, List.reverseAux]
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
                have herr : Pure.Utf8ErrProp inBytes idx := by
                  apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
                  rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
                  simp only [he0b, hedb, Bool.false_eq_true, ↓reduceIte, hc1, Bool.false_and]
                  cases inBytes.drop (idx + 2) ++ tail <;> rfl
                exact fromUtf8_v4_blk52 herr
              · simp only [↓reduceIte]
                exact fromUtf8_v4_blk46 hlen hidx1 htk
                  (fun tail => by
                    rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
                    simp only [he0b, hedb, Bool.false_eq_true, ↓reduceIte, hc1, Bool.true_and]
                    cases inBytes.drop (idx + 2) ++ tail <;> simp)
                  (fun b2 hc2 => by
                    change Pure.isUtf8 [b0, b1, b2] = true
                    rw [Pure.isUtf8_width3_eq hw3]
                    simp [he0b, hedb, hc1, hc2, Pure.isUtf8])
                  hnext
            · -- b0 ∈ 0xee..0xef → blk 44 → blk 45
              rw [h44]; simp only [↓reduceIte]
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
              dsimp only [List.reverse, List.reverseAux]
              refine wpOps_skipPure rfl fun env9 henv9 => ?_
              v4_eval henv9; rw [henv9]
              refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
              refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
              v4_term_simp
              rw [bv8_trunc32_zext64 b0, hee]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
              dsimp only [List.reverse, List.reverseAux]
              refine wpOps_skipPure rfl fun env10 henv10 => ?_
              v4_eval henv10; rw [henv10]
              refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
              refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
              v4_term_simp
              rw [bv8_trunc32_zext64_sext32 b1, utf8_cmn40_lt_iff b1]
              cases hc1 : Pure.isCont b1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have herr : Pure.Utf8ErrProp inBytes idx := by
                  apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
                  rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
                  simp only [he0b, hedb, Bool.false_eq_true, ↓reduceIte, hc1, Bool.false_and]
                  cases inBytes.drop (idx + 2) ++ tail <;> rfl
                exact fromUtf8_v4_blk49 herr
              · simp only [↓reduceIte]
                exact fromUtf8_v4_blk46 hlen hidx1 htk
                  (fun tail => by
                    rw [hdrop2 tail, Pure.isUtf8_width3_eq hw3]
                    simp only [he0b, hedb, Bool.false_eq_true, ↓reduceIte, hc1, Bool.true_and]
                    cases inBytes.drop (idx + 2) ++ tail <;> simp)
                  (fun b2 hc2 => by
                    change Pure.isUtf8 [b0, b1, b2] = true
                    rw [Pure.isUtf8_width3_eq hw3]
                    simp [he0b, hedb, hc1, hc2, Pure.isUtf8])
                  hnext
    · -- width ∉ {4, 3} → blk 16 (test width != 2)
      simp only [hw3, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env4 henv4 => ?_
      v4_eval henv4; rw [henv4]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      v4_term_simp
      rw [bv8_trunc32_zext64 (BitVec.ofNat 8 (Pure.expectedUtf8Width b0.toNat)),
          show (2#32 : BitVec 32) = BitVec.ofNat 32 2 from rfl]
      by_cases hw2 : Pure.expectedUtf8Width b0.toNat = 2
      · -- ==== 2-byte sequence (blk 17) ====
        have hne2 : (BitVec.zeroExtend 32 (BitVec.ofNat 8 (Pure.expectedUtf8Width b0.toNat)) !=
            BitVec.ofNat 32 2) = false := by
          rw [hw2]; decide
        rw [hne2]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        dsimp only [List.reverse, List.reverseAux]
        refine wpOps_skipPure rfl fun env5 henv5 => ?_
        v4_eval henv5; rw [henv5]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        v4_term_simp
        rw [hadd1, utf8Bv64_ule_iff_nat (by omega) (by omega)]
        by_cases hge1 : inBytes.length ≤ idx + 1
        · simp only [hge1, decide_true, ↓reduceIte]
          have hdrop : inBytes.drop idx = [b0] := by
            rw [List.drop_eq_getElem_cons hidx, List.drop_eq_nil_of_le hge1]
          exact fromUtf8_v4_blk51 (Pure.utf8ErrProp_of_eof hidx (by omega) htk
            (by rw [hdrop]; exact Pure.isUtf8_singleton_non_ascii hnot_ascii))
        · simp only [hge1, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hidx1 : idx + 1 < inBytes.length := by omega
          let b1 : BitVec 8 := inBytes[idx + 1]'hidx1
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine wpOps_skipPure rfl fun env6 henv6 => ?_
          v4_eval henv6; rw [henv6]
          refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes (idx + 1)
            [b1] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx1) ?_
          · rfl
          rw [utf8_val_decode_w8]
          refine wpOps_skipPure rfl fun env7 henv7 => ?_
          v4_eval henv7; rw [henv7]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
          v4_term_simp
          rw [utf8_cmn41_gt_iff b1]
          cases hc1 : Pure.isCont b1
          · simp only [Bool.not_false, ↓reduceIte]
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
            dsimp only [List.reverse, List.reverseAux]
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
            have herr : Pure.Utf8ErrProp inBytes idx := by
              apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
              rw [List.drop_eq_getElem_cons hidx, List.drop_eq_getElem_cons hidx1]
              change Pure.isUtf8 ((b0 :: b1 :: List.drop (idx + 2) inBytes) ++ tail) = false
              simp only [List.cons_append, Pure.isUtf8_width2_eq hw2, hc1, Bool.false_and]
            exact fromUtf8_v4_blk52 herr
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have htk2 : Pure.isUtf8 (inBytes.take (idx + 2)) = true := by
              apply Pure.isUtf8_take_step htk
              have h2 : (inBytes.drop idx).take 2 = [b0, b1] := by
                rw [List.drop_eq_getElem_cons hidx, List.drop_eq_getElem_cons hidx1]; rfl
              rw [h2, Pure.isUtf8_width2_eq hw2, hc1]; rfl
            exact fromUtf8_v4_blk2 (hnext (idx + 2) (by omega) (by omega) htk2)
      · -- ==== width = 0 (invalid lead byte) → blk 52 ====
        have hw0 : Pure.expectedUtf8Width b0.toNat = 0 :=
          bv8_width_eq0_of_non_ascii_ne b0 hsign hw4 hw3 hw2
        have hne2 : (BitVec.zeroExtend 32 (BitVec.ofNat 8 (Pure.expectedUtf8Width b0.toNat)) !=
            BitVec.ofNat 32 2) = true := by
          rw [hw0]; decide
        rw [hne2]; simp only [↓reduceIte]
        have herr : Pure.Utf8ErrProp inBytes idx := by
          apply Pure.utf8ErrProp_of_irrec hidx htk; intro tail
          rw [List.drop_eq_getElem_cons hidx, List.cons_append]
          exact Pure.isUtf8_width0_false hnot_ascii hw0 _
        exact fromUtf8_v4_blk52 herr

end VerifiedLibraries.RustStd

end
