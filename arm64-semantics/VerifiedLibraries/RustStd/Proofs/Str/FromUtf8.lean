/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Base

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8V4
import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8NonAscii

/-!
# `core::str::converts::from_utf8` & `<str>::from_utf8` Proof (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8`)

ProofLib V4 verification of:
1. `rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom` (`624` B / `156` instructions,
   backed by `.rodata` `UTF8_CHAR_WIDTH` table `lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom`),
   covering the 16-byte SWAR ASCII fast path (`blk 7..9`), scalar tail (`blk 10..13`),
   outer validation loop (`blk 3..6`), and non-ASCII multi-byte dispatch (`blk 14`),
   registering `@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8"]` via `#derive_fn_specs`.
2. `rNvMNtCs2kXltWtc1W_4core3stre9from_utf8Atom` (`4` B tail-call wrapper `b converts::from_utf8`),
   registering `@[fn_spec "_RNvMNtCs2kXltWtc1W_4core3stre9from_utf8"]` via `#derive_fn_specs alias`.
-/

set_option autoImplicit false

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

/-! ## 1. 16-Byte SWAR ASCII Chunk & Pure Helpers -/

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

private theorem leBytes64_ascii_of_mask0 {w : BitVec 64}
    (hm : (w &&& 0x8080808080808080#64) = 0#64) :
    ∀ b ∈ leBytes64 w, b.toNat < 128 := by
  intro b hb
  dsimp [leBytes64] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hbit (k : Nat) (_hk : 8 * k + 7 < 64)
      (hmk : (0x8080808080808080#64 : BitVec 64).getLsbD (8 * k + 7) = true) :
      (w.extractLsb' (8 * k) 8).toNat < 128 := by
    apply Pure.byteSign7FalseLt128
    rw [BitVec.getLsbD_extractLsb']
    have h78 : decide (7 < 8) = true := rfl
    rw [h78, Bool.true_and]
    have hc := congrArg (·.getLsbD (8 * k + 7)) hm
    rw [BitVec.getLsbD_and, hmk, Bool.and_true, BitVec.getLsbD_zero] at hc
    exact hc
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbit 0 (by decide) (by decide)
  · exact hbit 1 (by decide) (by decide)
  · exact hbit 2 (by decide) (by decide)
  · exact hbit 3 (by decide) (by decide)
  · exact hbit 4 (by decide) (by decide)
  · exact hbit 5 (by decide) (by decide)
  · exact hbit 6 (by decide) (by decide)
  · exact hbit 7 (by decide) (by decide)

private theorem mask64_or_eq_zero {a b : BitVec 64}
    (h : ((a ||| b) &&& 0x8080808080808080#64) = 0#64) :
    (a &&& 0x8080808080808080#64) = 0#64 ∧ (b &&& 0x8080808080808080#64) = 0#64 := by
  have hbool {x y z : Bool} (hb : ((x || y) && z) = false) :
      (x && z) = false ∧ (y && z) = false := by
    cases x <;> cases y <;> cases z <;> simp_all
  constructor
  · ext i hi
    have hbit := congrArg (fun x => x[i]'hi) h
    rw [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hbit
    rw [BitVec.getElem_and, BitVec.getElem_zero]
    exact (hbool hbit).1
  · ext i hi
    have hbit := congrArg (fun x => x[i]'hi) h
    rw [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hbit
    rw [BitVec.getElem_and, BitVec.getElem_zero]
    exact (hbool hbit).2

private theorem val_decode_w64_eq (bs : List (BitVec 8)) (hlen : bs.length = 8) :
    Val.decodeLE .w64 bs = .int .w64 (word64OfBytesLE bs 0) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  rfl

private theorem isUtf8_take_chunk16 {inBytes : List (BitVec 8)} {idx : Nat}
    (h16 : idx + 16 ≤ inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hm : (((word64OfBytesLE (readSlice inBytes (idx + 8) 8) 0 |||
             word64OfBytesLE (readSlice inBytes idx 8) 0) &&&
            0x8080808080808080#64) == 0#64) = true) :
    Pure.isUtf8 (inBytes.take (idx + 16)) = true := by
  let s0 := readSlice inBytes idx 8
  let s1 := readSlice inBytes (idx + 8) 8
  have hs0_len : s0.length = 8 := by simp [s0, readSlice]; omega
  have hs1_len : s1.length = 8 := by simp [s1, readSlice]; omega
  obtain ⟨hm1, hm0⟩ := mask64_or_eq_zero (beq_iff_eq.mp hm)
  have ht0 : s0 = leBytes64 (word64OfBytesLE s0 0) := by
    have h := (leBytes64_word64OfBytesLE (xs := s0) (off := 0) (by omega)).symm
    rwa [List.drop_zero, List.take_of_length_le (by omega : s0.length ≤ 8)] at h
  have ht1 : s1 = leBytes64 (word64OfBytesLE s1 0) := by
    have h := (leBytes64_word64OfBytesLE (xs := s1) (off := 0) (by omega)).symm
    rwa [List.drop_zero, List.take_of_length_le (by omega : s1.length ≤ 8)] at h
  have hs0_ascii : ∀ b ∈ s0, b.toNat < 128 := by
    rw [ht0]; exact leBytes64_ascii_of_mask0 hm0
  have hs1_ascii : ∀ b ∈ s1, b.toNat < 128 := by
    rw [ht1]; exact leBytes64_ascii_of_mask0 hm1
  have htk8 : Pure.isUtf8 (inBytes.take (idx + 8)) = true := by
    apply Pure.isUtf8_take_step htk
    change Pure.isUtf8 s0 = true
    rw [← List.append_nil s0, Pure.isUtf8_append_ascii hs0_ascii]; rfl
  have htk16 : Pure.isUtf8 (inBytes.take (idx + 8 + 8)) = true := by
    apply Pure.isUtf8_take_step htk8
    change Pure.isUtf8 s1 = true
    rw [← List.append_nil s1, Pure.isUtf8_append_ascii hs1_ascii]; rfl
  simpa [Nat.add_assoc] using htk16

private theorem bv8_tbnz31_iff (b : BitVec 8) :
    ((BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 0x80000000#64) != 0#64) =
      b.getLsbD 7 := by
  have h : ∀ c : BitVec 8,
      ((BitVec.zeroExtend 64 (BitVec.signExtend 32 c) &&& 0x80000000#64) != 0#64) =
        c.getLsbD 7 := by decide +kernel
  exact h b

private theorem utf8_x10_select_val {len : Nat} (hlen : len < 2 ^ 63) :
    (let v := if (BitVec.ofNat 64 len).ult 15#64 = true then Val.int .w64 0#64
              else Val.int .w64 (BitVec.ofNat 64 len - 15#64)
     if v.ty = Ty.int .w64 then v else Val.default (Ty.int .w64)) =
      Val.int .w64 (BitVec.ofNat 64 (if len < 15 then 0 else len - 15)) := by
  have h : (if (BitVec.ofNat 64 len).ult 15#64 = true then 0#64 else BitVec.ofNat 64 len - 15#64) =
      BitVec.ofNat 64 (if len < 15 then 0 else len - 15) := by
    simpa [BitVec.ult, BitVec.lt_def] using utf8_x10_init_eq hlen
  cases hc : (BitVec.ofNat 64 len).ult 15#64
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Val.ty]; rw [h]
  · simp only [hc, ↓reduceIte] at h
    simp only [↓reduceIte, Val.ty]; rw [h]

/-! ## 2. V4 Scalar Tail (`blk 10..13`), 16-Byte SWAR Loop (`blk 7..9`), & Outer Loop (`blk 3..6`) -/

/-- Scalar ASCII tail loop (`blk 11`, `+0x078`): scans ASCII bytes until end-of-slice (`blk 13 → 50`)
    or a non-ASCII byte (jumping back to `blk 3`). -/
private theorem fromUtf8_v4_blk11
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x10 x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx0 : Nat}
    (hlen : inBytes.length < 2 ^ 63)
    (hblk3 : ∀ idxN : Nat, idx0 ≤ idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      (∀ hlt : idxN < inBytes.length, (inBytes[idxN]'hlt).getLsbD 7 = true) →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 3
          (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length idxN)) :
    ∀ (rem idx : Nat),
      rem = inBytes.length - idx →
      idx0 ≤ idx →
      idx < inBytes.length →
      Pure.isUtf8 (inBytes.take idx) = true →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 11
          (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length idx)
  | 0, _, hrem, _, hidx, _ => by omega
  | rem' + 1, idx, hrem, hge0, hidx, htk => by
    let b : BitVec 8 := inBytes[idx]'hidx
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux, fromUtf8LoopArgs]
    refine wpOps_skipPure rfl fun env1 henv1 => ?_
    v4_eval henv1; rw [henv1]
    refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes idx
      [b] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx) ?_
    · rfl
    rw [utf8_val_decode_w8]
    refine wpOps_skipPure rfl fun env2 henv2 => ?_
    v4_eval henv2; rw [henv2]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    rw [bv8_tbnz31_iff b]
    cases hs : b.getLsbD 7
    · -- ASCII byte: advance to blk 12
      simp only [Bool.false_eq_true, ↓reduceIte]
      have htk1 : Pure.isUtf8 (inBytes.take (idx + 1)) = true :=
        Pure.isUtf8_take_ascii1 hidx hs htk
      have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env3 henv3 => ?_
      v4_eval henv3; rw [henv3]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      v4_term_simp
      rw [hadd1, utf8Bv64_ne_iff_nat (by omega) (by omega)]
      by_cases heq : inBytes.length = idx + 1
      · have hd : decide (inBytes.length ≠ idx + 1) = false := decide_eq_false (by omega)
        rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hok : Pure.isUtf8 inBytes = true := by
          rw [← heq, List.take_length] at htk1; exact htk1
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        dsimp only [List.reverse, List.reverseAux]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
        exact fromUtf8_v4_blk50 hok
      · have hd : decide (inBytes.length ≠ idx + 1) = true := decide_eq_true heq
        rw [hd]; simp only [↓reduceIte]
        exact fromUtf8_v4_blk11 hlen hblk3 rem' (idx + 1) (by omega) (by omega) (by omega) htk1
    · -- Non-ASCII byte: return to blk 3 at `idx`
      simp only [↓reduceIte]
      exact hblk3 idx hge0 (by omega) htk (fun _ => hs)

/-- Scalar tail entry (`blk 10`, `+0x070`). -/
private theorem fromUtf8_v4_blk10
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x10 x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hlen : inBytes.length < 2 ^ 63)
    (hle : idx ≤ inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hblk3 : ∀ idxN : Nat, idx ≤ idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      (∀ hlt : idxN < inBytes.length, (inBytes[idxN]'hlt).getLsbD 7 = true) →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 3
          (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length idxN)) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 10
        (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length idx) := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8LoopArgs]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1; rw [henv1]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  v4_term_simp
  rw [utf8Bv64_ule_iff_nat (by omega) (by omega)]
  by_cases hge : inBytes.length ≤ idx
  · simp only [hge, decide_true, ↓reduceIte]
    exact hblk3 idx (by omega) hle htk (fun hlt => by omega)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact fromUtf8_v4_blk11 hlen hblk3 (inBytes.length - idx) idx rfl (by omega) (by omega) htk

/-- 16-byte SWAR ASCII loop (`blk 8`, `+0x054` → `blk 9` → `blk 7` / `blk 10`). -/
private theorem fromUtf8_v4_blk8
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx0 : Nat}
    (hlen : inBytes.length < 2 ^ 63)
    (hblk3 : ∀ idxN : Nat, idx0 ≤ idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      (∀ hlt : idxN < inBytes.length, (inBytes[idxN]'hlt).getLsbD 7 = true) →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 3
          (fromUtf8LoopArgs inPtr sretPtr
            (BitVec.ofNat 64 (if inBytes.length < 15 then 0 else inBytes.length - 15))
            x11 tabAddr inBytes.length idxN)) :
    ∀ (rem idx : Nat),
      rem = inBytes.length - idx →
      idx0 ≤ idx →
      idx ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idx) = true →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 8
          (fromUtf8LoopArgs inPtr sretPtr
            (BitVec.ofNat 64 (if inBytes.length < 15 then 0 else inBytes.length - 15))
            x11 tabAddr inBytes.length idx) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx hrem hge0 hle htk
    let lim := if inBytes.length < 15 then 0 else inBytes.length - 15
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux, fromUtf8LoopArgs]
    refine wpOps_skipPure rfl fun env1 henv1 => ?_
    v4_eval henv1; rw [henv1]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    have hlim_lt : lim < 2 ^ 64 := by dsimp only [lim]; split <;> omega
    rw [utf8Bv64_ule_iff_nat hlim_lt (by omega)]
    by_cases hge : lim ≤ idx
    · simp only [hge, decide_true, ↓reduceIte]
      exact fromUtf8_v4_blk10 hlen hle htk
        (fun idxN hgeI hleN htkN hnon => hblk3 idxN (by omega) hleN htkN hnon)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h16 : idx + 16 ≤ inBytes.length := by dsimp only [lim] at hge; split at hge <;> omega
      have h8_1 : idx + 8 ≤ inBytes.length := by omega
      have hadd8 : (inPtr + BitVec.ofNat 64 idx) + 8#64 = inPtr + BitVec.ofNat 64 (idx + 8) := by
        have h : BitVec.ofNat 64 idx + 8#64 = BitVec.ofNat 64 (idx + 8) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [BitVec.add_assoc, h]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env2 henv2 => ?_
      v4_eval henv2; rw [henv2]
      refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ inPtr dqIn inBytes idx
        (readSlice inBytes idx 8) ?_ (by simp [MemW.bytes]; omega) rfl ?_
      · rfl
      rw [val_decode_w64_eq _ (by simp [readSlice]; omega)]
      refine wpOps_skipPure rfl fun env3 henv3 => ?_
      v4_eval henv3; rw [henv3]
      refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ inPtr dqIn inBytes (idx + 8)
        (readSlice inBytes (idx + 8) 8) ?_ (by simp [MemW.bytes]; omega) rfl ?_
      · change (inPtr + BitVec.ofNat 64 idx) + 8#64 = inPtr + BitVec.ofNat 64 (idx + 8)
        exact hadd8
      rw [val_decode_w64_eq _ (by simp [readSlice]; omega)]
      refine wpOps_skipPure rfl fun env4 henv4 => ?_
      v4_eval henv4; rw [henv4]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      v4_term_simp
      cases hm : (((word64OfBytesLE (readSlice inBytes (idx + 8) 8) 0 |||
                    word64OfBytesLE (readSlice inBytes idx 8) 0) &&&
                   0x8080808080808080#64) == 0#64)
      · -- Non-ASCII byte inside the 16-byte chunk → scalar tail blk 10
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fromUtf8_v4_blk10 hlen hle htk
          (fun idxN hgeI hleN htkN hnon => hblk3 idxN (by omega) hleN htkN hnon)
      · -- All 16 bytes ASCII → blk 7 (`idx + 16`) → blk 8
        simp only [↓reduceIte]
        have htk16 : Pure.isUtf8 (inBytes.take (idx + 16)) = true :=
          isUtf8_take_chunk16 h16 htk hm
        have hadd16 : BitVec.ofNat 64 idx + 16#64 = BitVec.ofNat 64 (idx + 16) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        dsimp only [List.reverse, List.reverseAux]
        refine wpOps_skipPure rfl fun env5 henv5 => ?_
        v4_eval henv5; rw [henv5]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
        v4_term_simp
        rw [hadd16]
        exact ih (inBytes.length - (idx + 16)) (by omega) (idx + 16) rfl (by omega) (by omega) htk16

/-- Outer loop body (`blk 4`, `+0x034`): dispatches non-ASCII bytes via `blk 14` and advances
    ASCII bytes either via `blk 8` (16-byte SWAR + scalar tail) or `blk 6` (`idx + 1`). -/
private theorem fromUtf8_v4_blk4
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hlen : inBytes.length < 2 ^ 63)
    (hidx : idx < inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hnext : ∀ idxN : Nat, idx < idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 3
          (fromUtf8LoopArgs inPtr sretPtr
            (BitVec.ofNat 64 (if inBytes.length < 15 then 0 else inBytes.length - 15))
            x11 tabAddr inBytes.length idxN)) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 4
        (fromUtf8LoopArgs inPtr sretPtr
          (BitVec.ofNat 64 (if inBytes.length < 15 then 0 else inBytes.length - 15))
          x11 tabAddr inBytes.length idx) := by
  let b : BitVec 8 := inBytes[idx]'hidx
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8LoopArgs]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1; rw [henv1]
  refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes idx
    [b] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx) ?_
  · rfl
  rw [utf8_val_decode_w8]
  refine wpOps_skipPure rfl fun env2 henv2 => ?_
  v4_eval henv2; rw [henv2]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  v4_term_simp
  rw [bv8_tbnz31_iff b]
  cases hs : b.getLsbD 7
  · -- ASCII byte: enter blk 5 (alignment check)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux]
    refine wpOps_skipPure rfl fun env3 henv3 => ?_
    v4_eval henv3; rw [henv3]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    by_cases halign :
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 x11 - BitVec.truncate 32 (BitVec.ofNat 64 idx)) &&&
          7#64) == 0#64) = true
    · simp only [halign, ↓reduceIte]
      -- Aligned → blk 8 (16-byte SWAR + scalar tail). Since `inBytes[idx]` is ASCII,
      -- `blk 8 / blk 10 / blk 11` only returns to `blk 3` at `idxN > idx`!
      exact fromUtf8_v4_blk8 (idx0 := idx) hlen
        (fun idxN hgeI hleN htkN hnon => by
          have hgt : idx < idxN := by
            by_cases heq : idxN = idx
            · subst heq
              have htrue := hnon hidx
              exact absurd htrue (by rw [hs]; decide)
            · omega
          exact hnext idxN hgt hleN htkN)
        (inBytes.length - idx) idx rfl (by omega) (by omega) htk
    · simp only [halign]
      -- Unaligned → blk 6 (`idx + 1`) → blk 3
      have htk1 : Pure.isUtf8 (inBytes.take (idx + 1)) = true :=
        Pure.isUtf8_take_ascii1 hidx hs htk
      have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env4 henv4 => ?_
      v4_eval henv4; rw [henv4]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      v4_term_simp
      rw [hadd1]
      exact hnext (idx + 1) (by omega) (by omega) htk1
  · -- Non-ASCII byte: dispatch via blk 14
    simp only [↓reduceIte]
    exact fromUtf8_v4_blk14 hlen hidx hs htk hnext

/-- Outer loop header (`blk 3`, `+0x02c`), closed by strong induction on `inBytes.length - idx`. -/
private theorem fromUtf8_v4_blk3
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)}
    (hlen : inBytes.length < 2 ^ 63) :
    ∀ (rem idx : Nat),
      rem = inBytes.length - idx →
      idx ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idx) = true →
      fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
          (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 3
          (fromUtf8LoopArgs inPtr sretPtr
            (BitVec.ofNat 64 (if inBytes.length < 15 then 0 else inBytes.length - 15))
            x11 tabAddr inBytes.length idx) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx hrem hle htk
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux, fromUtf8LoopArgs]
    refine wpOps_skipPure rfl fun env1 henv1 => ?_
    v4_eval henv1; rw [henv1]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    rw [utf8Bv64_ule_iff_nat (by omega) (by omega)]
    by_cases hge : inBytes.length ≤ idx
    · simp only [hge, decide_true, ↓reduceIte]
      have heq : idx = inBytes.length := by omega
      have hok : Pure.isUtf8 inBytes = true := by simpa [heq, List.take_length] using htk
      exact fromUtf8_v4_blk50 hok
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact fromUtf8_v4_blk4 hlen (by omega) htk
        (fun idxN hgt hleN htkN =>
          ih (inBytes.length - idxN) (by omega) idxN rfl hleN htkN)

/-! ## 3. Exported `fromUtf8_atom_ok`, `fromUtf8_sym_ok`, & `<str>::from_utf8` Alias -/

private def fromUtf8V4Spec (pl : LinkPlacement) (inPtr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId_sret 2
  pre := fun args =>
    let sretPtr := (args.getD 2 (.int .w64 0#64)).as64
    ⌜inBytes.length < 2 ^ 63 ∧
     args = [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 inBytes.length), .int .w64 sretPtr]⌝ ∗
    ptsTo inPtr dqIn inBytes ∗
    ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id) .discarded
      lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
    ptsToUninit sretPtr 24
  post := fun args _ =>
    let sretPtr := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo inPtr dqIn inBytes ∗ Utf8RetAt sretPtr inPtr inBytes

private instance sepNoTpidr_utf8RetAt (sret inPtr : BitVec 64) (inBytes : List (BitVec 8)) :
    SepNoTpidr (Utf8RetAt sret inPtr inBytes) := by
  dsimp only [Utf8RetAt]
  infer_instance

private instance sepNoTpidr_fromUtf8V4Spec_pre (pl : LinkPlacement) (inPtr : BitVec 64)
    (dqIn : Dfrac) (inBytes : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((fromUtf8V4Spec pl inPtr dqIn inBytes).pre args) := by
  dsimp only [fromUtf8V4Spec]
  infer_instance

private instance sepNoTpidr_fromUtf8V4Spec_post (pl : LinkPlacement) (inPtr : BitVec 64)
    (dqIn : Dfrac) (inBytes : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((fromUtf8V4Spec pl inPtr dqIn inBytes).post args rets) := by
  dsimp only [fromUtf8V4Spec]
  infer_instance

public theorem fromUtf8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inPtr : BitVec 64) (dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ∗
       RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl)
      (fromUtf8Spec inPtr dqIn inBytes) := by
  apply AbiCallOk.absorb_pers_ctx
  let tabAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => tabAddr
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hLower : Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl)
      envCtx ccSret2 0 .sysv fromUtf8_l2 :=
    fromUtf8_lower_l2 onExit pl _ envCtx Entails.rfl rfl
  have hcc : ∀ rb : MachineRegs,
      readCallConvArgs ccSret2 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] :=
    fun _ => rfl
  refine abiCallOk_of_v4_tpidr (v4Spec := fromUtf8V4Spec pl inPtr dqIn inBytes)
    (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    simp only [AbiSpec.withPersCtx, fromUtf8Spec, fromUtf8V4Spec, hcc, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    refine Entails.trans (sepConj_mono utf8WidthTab_ro_to_ptsTo Entails.rfl) ?_
    refine Entails.trans (by sep_frame :
      ((⌜tabAddr.toNat + 256 ≤ 2 ^ 48⌝ ∗
        ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes) ∗
       ⌜inBytes.length < 2 ^ 63 ∧ rb.x0 = inPtr ∧ rb.x1 = BitVec.ofNat 64 inBytes.length ∧
        inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
       ptsTo inPtr dqIn inBytes ∗ ptsToUninit rb.x8 24) ⊢
      (⌜inBytes.length < 2 ^ 63 ∧ rb.x0 = inPtr ∧ rb.x1 = BitVec.ofNat 64 inBytes.length ∧
        inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
       ptsTo inPtr dqIn inBytes ∗
       ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
       ptsToUninit rb.x8 24)) ?_
    apply pure_sepConj_elim_left; rintro ⟨hlen, hx0, hx1, _, _⟩
    rw [hx0, hx1]
    refine pure_sepConj_intro_left ⟨hlen, rfl⟩ Entails.rfl
  · intro rb _
    simp only [AbiSpec.withPersCtx, fromUtf8Spec, fromUtf8V4Spec, hcc, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    exact Entails.rfl
  · intro tp args ab
    dsimp only [fromUtf8V4Spec, allocaRes, fromUtf8_l2]
    change ((⌜inBytes.length < 2 ^ 63 ∧
        args = [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 inBytes.length),
          .int .w64 (args.getD 2 (.int .w64 0#64)).as64]⌝ ∗
        fromUtf8V4Res (args.getD 2 (.int .w64 0#64)).as64 inPtr tabAddr dqIn inBytes) ∗ emp) ⊢ _
    let sretPtr := (args.getD 2 (.int .w64 0#64)).as64
    refine Entails.trans (by sep_frame :
      ((⌜inBytes.length < 2 ^ 63 ∧
          args = [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 inBytes.length), .int .w64 sretPtr]⌝ ∗
        fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes) ∗ emp) ⊢
      (⌜inBytes.length < 2 ^ 63 ∧
          args = [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 inBytes.length), .int .w64 sretPtr]⌝ ∗
        fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes)) ?_
    apply pure_sepConj_elim_left; rintro ⟨hlen, hargs⟩
    have hpost_eq :
        (fun (_ : List Val) => |==> (emp ∗ (ptsTo inPtr dqIn inBytes ∗ Utf8RetAt sretPtr inPtr inBytes))) =
        fromUtf8V4Post sretPtr inPtr dqIn inBytes := by
      funext _; dsimp only [fromUtf8V4Post]; rw [emp_sepConj]
    change fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } fromUtf8_l2 ab
        (fun _ => |==> (emp ∗ (ptsTo inPtr dqIn inBytes ∗ Utf8RetAt sretPtr inPtr inBytes)))
        (fun _ => |==> (emp ∗ (ptsTo inPtr dqIn inBytes ∗ Utf8RetAt sretPtr inPtr inBytes)))
        (fun out _ => onExit out) 0 args
    rw [hpost_eq, hargs]
    -- Step blk 0
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux]
    refine wpOps_skipPure rfl fun env1 henv1 => ?_
    v4_eval henv1; rw [henv1]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    by_cases hlen0 : inBytes.length = 0
    · have hnil : inBytes = [] := List.eq_nil_of_length_eq_zero hlen0
      have hbeq : (BitVec.ofNat 64 inBytes.length == 0#64) = true := by rw [hlen0]; rfl
      rw [hbeq]; simp only [↓reduceIte]
      exact fromUtf8_v4_blk50 (by rw [hnil]; rfl)
    · have hbeq : (BitVec.ofNat 64 inBytes.length == 0#64) = false := by
        apply beq_false_of_ne; intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inBytes.length < 2 ^ 64)] at ht
        omega
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Step blk 1 → blk 4
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env2 henv2 => ?_
      v4_eval henv2; rw [henv2]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      v4_term_simp
      rw [utf8_x10_select_val hlen]
      have hsym : arm64V4Arch.symAddr envCtx 0 + BitVec.ofInt 64 0 = tabAddr := by
        simp [envCtx, arm64V4Arch]
      rw [hsym]
      exact fromUtf8_v4_blk4 hlen (by omega) (by rfl)
        (fun idxN _ hleN htkN =>
          fromUtf8_v4_blk3 hlen (inBytes.length - idxN) idxN rfl hleN htkN)

#derive_fn_specs sym "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8"
  from fromUtf8_atom_ok as fromUtf8_sym_ok

#derive_fn_specs alias "_RNvMNtCs2kXltWtc1W_4core3stre9from_utf8"
  atom rNvMNtCs2kXltWtc1W_4core3stre9from_utf8Atom
  to fromUtf8_sym_ok
  as str_fromUtf8
  using (fromUtf8Spec_frameX16 _ _ _)

end VerifiedLibraries.RustStd
