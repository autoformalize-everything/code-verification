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

import ProofLib.Core.V4.Tactics
import ProofLib.Solvers
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# `core::str::converts::from_utf8` Contract, Exits, & 3/4-Byte Continuations (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Base`)

Defines:
- `Utf8RetAt` (24-byte `Result<&str, Utf8Error>` `sret` postcondition carrying `Pure.isUtf8 = true`
  on `Ok` and the `Pure.Utf8ErrProp` `valid_up_to` witness on `Err`),
- `fromUtf8Spec` (AAPCS64 contract for `core::str::converts::from_utf8` and `<str>::from_utf8`),
- `isValidUtf8Bytes_iff_isUtf8` bridging `AtomSep.ABI.Rust.IsValidUtf8Bytes` to `Pure.isUtf8`,
- `.rodata` `UTF8_CHAR_WIDTH` table certification (`utf8WidthTab_length`, `utf8WidthTab_spec`),
- V4 `wpBlockTerm` exit blocks (`blk 48..54`) and 3-byte / 4-byte continuation helpers (`blk 39`, `blk 46`)
  over `Str.FromUtf8V4.fromUtf8_l2`.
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

/-! ## 1. Return Slot Invariant, `IsValidUtf8Bytes` Bridge, & Contract -/

/-- Exact equivalence between `AtomSep.ABI.Rust.IsValidUtf8Bytes` and `Pure.isUtf8`. -/
theorem isValidUtf8Bytes_iff_isUtf8 (bs : List (BitVec 8)) :
    IsValidUtf8Bytes bs ↔ Pure.isUtf8 bs = true :=
  Pure.utf8ByteArray_isValidUTF8_iff_isUtf8 bs

/-- Postcondition on the 24-byte `Result<&str, Utf8Error>` `sret` slot (`[sret] = 0` on `Ok`,
    `[sret] = 1` with `valid_up_to` witness `idx` at `[sret + 8]` on `Err`). -/
@[expose] def Utf8RetAt (sret inPtr : BitVec 64) (inBytes : List (BitVec 8)) : SepProp :=
  (⌜Pure.isUtf8 inBytes = true⌝ ∗
   ptsToU64 sret .full 0#64 ∗
   ptsTo (sret + 8#64) .full (leBytes64 inPtr ++ leBytes64 (BitVec.ofNat 64 inBytes.length))) ∨ₛ
  (∃ₛ idx : Nat,
   ⌜Pure.Utf8ErrProp inBytes idx⌝ ∗
   ptsToU64 sret .full 1#64 ∗
   ptsToU64 (sret + 8#64) .full (BitVec.ofNat 64 idx) ∗
   ptsToUninit (sret + 16#64) 8)

theorem utf8RetAt_to_uninit (sret inPtr : BitVec 64) (inBytes : List (BitVec 8)) :
    Utf8RetAt sret inPtr inBytes ⊢ |==> ptsToUninit sret 24 := by
  unfold Utf8RetAt
  apply sepOr_elim
  · apply pure_sepConj_elim_left; intro _hok
    have hpair : ptsTo (sret + 8#64) .full
        (leBytes64 inPtr ++ leBytes64 (BitVec.ofNat 64 inBytes.length)) =
        (ptsToU64 (sret + 8#64) .full inPtr ∗
         ptsToU64 ((sret + 8#64) + 8#64) .full (BitVec.ofNat 64 inBytes.length)) := by
      dsimp only [ptsToU64]
      have hlen : (leBytes64 inPtr).length = 8 := by simp [leBytes64]
      have h16 : (leBytes64 inPtr).length +
          (leBytes64 (BitVec.ofNat 64 inBytes.length)).length ≤ 2 ^ 64 := by
        simp [leBytes64]
      rw [ptsTo_append h16, hlen]
    rw [hpair]
    stack_frame join sret
    exact bupd_intro _
  · apply sepExists_elim; intro idx
    apply pure_sepConj_elim_left; intro _herr
    stack_frame join sret
    exact bupd_intro _

/-- AAPCS64 contract for `core::str::converts::from_utf8(v: &[u8]) -> Result<&str, Utf8Error>`
    (and its tail-call wrapper `<str>::from_utf8`). -/
@[expose] def fromUtf8Spec (inPtr : BitVec 64) (dqIn : Dfrac) (inBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜inBytes.length < 2 ^ 63 ∧
     rb.x0 = inPtr ∧
     rb.x1 = BitVec.ofNat 64 inBytes.length ∧
     inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧
     rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dqIn inBytes ∗
    ptsToUninit rb.x8 24
  post := fun rb _ =>
    ptsTo inPtr dqIn inBytes ∗
    Utf8RetAt rb.x8 inPtr inBytes

#derive_abi_frames fromUtf8Spec

/-! ## 2. `.rodata` `UTF8_CHAR_WIDTH` Table Certification & Shared Helpers -/

theorem utf8ReadSlice_one_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    readSlice bs i 1 = [bs[i]'hi] := by
  unfold readSlice
  cases h : bs.drop i with
  | nil => have := congrArg List.length h; simp at this; omega
  | cons x _ =>
    have hx : bs[i]? = some x := by
      simpa [h] using (List.getElem?_drop (xs := bs) (i := i) (j := 0)).symm
    rw [List.getElem?_eq_getElem hi] at hx
    cases hx; rfl

set_option maxRecDepth 100000 in
theorem utf8WidthTab_length :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes.length = 256 := by decide

set_option maxRecDepth 100000 in
theorem utf8WidthTab_spec (b : BitVec 8) :
    (lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes[b.toNat]'(by
      rw [utf8WidthTab_length]; exact b.isLt)).toNat = Pure.expectedUtf8Width b.toNat := by
  have hall : Pure.allIndexed (fun i v => v.toNat == Pure.expectedUtf8Width i)
      lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes 0 = true := by decide
  have hlt : b.toNat < lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes.length := by
    rw [utf8WidthTab_length]; exact b.isLt
  have hb := Pure.allIndexed_getElem lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes 0 b.toNat hlt hall
  simpa [beq_iff_eq] using hb

theorem utf8WidthTab_ro_to_ptsTo {pl : LinkPlacement} :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl ⊢
      ⌜(pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat + 256 ≤ 2 ^ 48⌝ ∗
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id) .discarded
          lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes := by
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := (dataAtomRealizesSlice_bounds hreal).2.2
  rw [dataAtomRealizesSlice_noRelocs_eq hreal rfl utf8WidthTab_length]
  exact pure_sepConj_intro_left hb Entails.rfl

theorem utf8Bv64_le_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = decide (a ≤ b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt hb
  by_cases h : a ≤ b <;> simp [BitVec.le_def, ha', hb', h]

theorem utf8Bv64_ne_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [hne, h]

theorem utf8_x10_init_eq {len : Nat} (hlen : len < 2 ^ 63) :
    (if decide (BitVec.ofNat 64 len < 15#64) = true then 0#64
     else BitVec.ofNat 64 len - 15#64) =
      BitVec.ofNat 64 (if len < 15 then 0 else len - 15) := by
  have hlt : decide (BitVec.ofNat 64 len < 15#64) = decide (len < 15) := by
    have ha : (BitVec.ofNat 64 len).toNat = len := Nat.mod_eq_of_lt (by omega)
    by_cases h : len < 15 <;> simp [BitVec.lt_def, ha, h]
  rw [hlt]
  by_cases h : len < 15
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len - 15 < 2 ^ 64)]
    omega

/-! ## 3. Shared V4 State, Pure BitVec-8 Checkers, & Exit Blocks -/

/-- V4 `wpBlockTerm` postcondition for `from_utf8` (with `|==>` for `sret + 16` uninit coercion). -/
@[expose] def fromUtf8V4Post (sretPtr inPtr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) : List Val → SepProp :=
  fun _ => |==> (ptsTo inPtr dqIn inBytes ∗ Utf8RetAt sretPtr inPtr inBytes)

/-- V4 live memory resources threaded across all `from_utf8` blocks. -/
@[expose] def fromUtf8V4Res (sretPtr inPtr tabAddr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) : SepProp :=
  ptsTo inPtr dqIn inBytes ∗
  ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
  ptsToUninit sretPtr 24

/-- Canonical 7-argument parameter list for main-loop blocks (`blk 3..12, 17, 39, 41, 46`). -/
@[expose] def fromUtf8LoopArgs (inPtr sretPtr x10 x11 tabAddr : BitVec 64)
    (len idx : Nat) : List Val :=
  [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 len), .int .w64 sretPtr,
   .int .w64 (BitVec.ofNat 64 idx), .int .w64 x10, .int .w64 x11, .int .w64 tabAddr]

theorem utf8_val_decode_w8 (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  rfl

theorem utf8_val_encode_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  rfl

theorem utf8_cmn41_gt_iff (b : BitVec 8) :
    let x := b.signExtend 32
    let s := x + 0x41#32
    ((s != 0#32) && !((s.slt 0#32) != evalOvfPred .addS .w32 x 0x41#32)) =
      !Pure.isCont b := by
  have h : ∀ c : BitVec 8,
      let x := c.signExtend 32
      let s := x + 0x41#32
      ((s != 0#32) && !((s.slt 0#32) != evalOvfPred .addS .w32 x 0x41#32)) =
        !Pure.isCont c := by decide +kernel
  exact h b

theorem utf8_cmn40_lt_iff (b : BitVec 8) :
    let x := b.signExtend 32
    let s := x + 0x40#32
    ((s.slt 0#32) != evalOvfPred .addS .w32 x 0x40#32) =
      Pure.isCont b := by
  have h : ∀ c : BitVec 8,
      let x := c.signExtend 32
      let s := x + 0x40#32
      ((s.slt 0#32) != evalOvfPred .addS .w32 x 0x40#32) =
        Pure.isCont c := by decide +kernel
  exact h b

theorem utf8Bv64_ule_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt hb
  simp [BitVec.ule, ha', hb']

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

private theorem wpOps_cons_store_uninit_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp) (addr : BitVec 64) {n : Nat}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (F ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k)
    (hn : n = w.bytes := by rfl) :
    (ptsToUninit addr n ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  subst hn
  exact ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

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

private theorem ptsToUninit_24_split_8_8_8 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
       ptsToUninit (sretPtr + 8#64 + 8#64) 8) := by
  have h1 := ptsToUninit_split sretPtr 8 16 (by omega)
  have h2 := ptsToUninit_split (sretPtr + 8#64) 8 8 (by omega)
  rw [h1, h2]

private theorem ptsToUninit_24_split_8_8_2_6 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
       ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6) := by
  have h1 := ptsToUninit_split sretPtr 8 16 (by omega)
  have h2 := ptsToUninit_split (sretPtr + 8#64) 8 8 (by omega)
  have haddr : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := by bv_solve
  have h3 := ptsToUninit_split (sretPtr + 16#64) 2 6 (by omega)
  rw [h1, h2, haddr, h3]

private theorem ptsTo_w16_join_uninit6 (p : BitVec 64) (v : BitVec 16) :
    (ptsTo p .full (Val.encodeLE .w16 (.int .w16 v)) ∗ ptsToUninit (p + 2#64) 6) ⊢
      |==> ptsToUninit p 8 := by
  have hlen : (Val.encodeLE .w16 (.int .w16 v)).length = 2 := Val.encodeLE_length .w16 _
  have h1 : ptsTo p .full (Val.encodeLE .w16 (.int .w16 v)) ⊢ |==> ptsToUninit p 2 := by
    simpa [hlen] using ptsTo_uninit_of_full p (Val.encodeLE .w16 (.int .w16 v))
  have h2 : (ptsTo p .full (Val.encodeLE .w16 (.int .w16 v)) ∗ ptsToUninit (p + 2#64) 6) ⊢
      |==> (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 6) :=
    bupd_sep_pairG (L := AtomSep.IPM.instIpmLogicAtomSep) h1 (bupd_intro _)
  refine Entails.trans h2 ?_
  rw [← ptsToUninit_split p 2 6 (by omega)]
  exact Entails.rfl

private theorem fromUtf8_err_finish {sretPtr inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat} (v16 : BitVec 16)
    (herr : Pure.Utf8ErrProp inBytes idx) :
    ((ptsTo inPtr dqIn inBytes ∗
      ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
      ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w16 (.int .w16 v16)) ∗
      ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
     ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 1#64))) ⊢
      fromUtf8V4Post sretPtr inPtr dqIn inBytes [] := by
  dsimp only [fromUtf8V4Post, Utf8RetAt]
  rw [utf8_val_encode_w64, utf8_val_encode_w64]
  have h1 :
      ((ptsTo inPtr dqIn inBytes ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 idx)) ∗
        ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w16 (.int .w16 v16)) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo sretPtr .full (leBytes64 1#64)) ⊢
      ((ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w16 (.int .w16 v16)) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToU64 sretPtr .full 1#64 ∗
        ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx))) := by
    dsimp only [ptsToU64]; sep_frame
  refine Entails.trans h1 ?_
  refine Entails.trans
    (bupd_sep_pairG (L := AtomSep.IPM.instIpmLogicAtomSep)
      (ptsTo_w16_join_uninit6 (sretPtr + 16#64) v16) (bupd_intro _))
    (bupd_mono ?_)
  refine Entails.trans (by
      change (ptsToUninit (sretPtr + 16#64) 8 ∗
        (ptsTo inPtr dqIn inBytes ∗ ptsToU64 sretPtr .full 1#64 ∗
         ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx))) ⊢
        (ptsTo inPtr dqIn inBytes ∗
          (⌜Pure.Utf8ErrProp inBytes idx⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗
           ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
           ptsToUninit (sretPtr + 16#64) 8))
      sep_frame) ?_
  exact sepConj_mono Entails.rfl
    (Entails.trans
      (sepExists_intro (fun idx =>
        ⌜Pure.Utf8ErrProp inBytes idx⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗
        ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 idx) ∗
        ptsToUninit (sretPtr + 16#64) 8) idx)
      (sepOr_intro_right _ _))

/-- `Ok` exit (`blk 50`, `+0x20c`). -/
theorem fromUtf8_v4_blk50
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr tabAddr : BitVec 64} {dqIn : Dfrac} {inBytes : List (BitVec 8)}
    (hutf8 : Pure.isUtf8 inBytes = true) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 50
        [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 inBytes.length), .int .w64 sretPtr] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8V4Res]
  rw [ptsToUninit_24_split_8_8_8 sretPtr]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine Entails.trans (by sep_frame :
      (ptsTo inPtr dqIn inBytes ∗
       ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
       (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 8#64 + 8#64) 8)) ⊢
      (ptsToUninit (sretPtr + 8#64) 8 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 8#64 + 8#64) 8))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (sretPtr + 8#64) ?_ ?_
  · rfl
  refine wpOps_skipPure rfl fun env2 henv2 => ?_
  v4_eval henv2
  rw [henv2]
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 8#64 + 8#64) 8) ∗
       ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 inPtr))) ⊢
      (ptsToUninit (sretPtr + 8#64 + 8#64) 8 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 inPtr))))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (sretPtr + 8#64 + 8#64) ?_ ?_
  · rfl
  refine wpOps_skipPure rfl fun env3 henv3 => ?_
  v4_eval henv3
  rw [henv3]
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 inPtr))) ∗
       ptsTo (sretPtr + 8#64 + 8#64) .full
         (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 inBytes.length)))) ⊢
      (ptsToUninit sretPtr 8 ∗
       (ptsTo inPtr dqIn inBytes ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 inPtr)) ∗
        ptsTo (sretPtr + 8#64 + 8#64) .full
          (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 inBytes.length)))))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr ?_ ?_
  · rfl
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [fromUtf8V4Post, Utf8RetAt]
  v4_term_simp
  refine Entails.trans ?_ (bupd_intro _)
  rw [utf8_val_encode_w64, utf8_val_encode_w64, utf8_val_encode_w64]
  have hjoin :
      (ptsTo (sretPtr + 8#64) .full (leBytes64 inPtr) ∗
       ptsTo (sretPtr + 8#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 inBytes.length))) =
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 inPtr ++ leBytes64 (BitVec.ofNat 64 inBytes.length)) := by
    have hlen : (leBytes64 inPtr).length = 8 := by simp [leBytes64]
    have h16 : (leBytes64 inPtr).length +
        (leBytes64 (BitVec.ofNat 64 inBytes.length)).length ≤ 2 ^ 64 := by
      simp [leBytes64]
    rw [ptsTo_append h16, hlen]
  refine Entails.trans (by
      change _ ⊢ (ptsTo inPtr dqIn inBytes ∗
        (⌜Pure.isUtf8 inBytes = true⌝ ∗ ptsToU64 sretPtr .full 0#64 ∗
         ptsTo (sretPtr + 8#64) .full
           (leBytes64 inPtr ++ leBytes64 (BitVec.ofNat 64 inBytes.length))))
      rw [← hjoin]
      dsimp only [ptsToU64]
      sep_frame) ?_
  exact sepConj_mono Entails.rfl (sepOr_intro_left _ _)

/-- `Err` exit (`blk 49`, `+0x1f4`). -/
theorem fromUtf8_v4_blk49
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr tabAddr e13 e14 : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (herr : Pure.Utf8ErrProp inBytes idx) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 49
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 e13, .int .w64 e14] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8V4Res]
  rw [ptsToUninit_24_split_8_8_2_6 sretPtr]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine Entails.trans (by sep_frame :
      (ptsTo inPtr dqIn inBytes ∗
       ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
       (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6)) ⊢
      (ptsToUninit (sretPtr + 8#64) 8 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (sretPtr + 8#64) ?_ ?_
  · rfl
  refine wpOps_skipPure rfl fun env2 henv2 => ?_
  v4_eval henv2
  rw [henv2]
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx)))) ⊢
      (ptsToUninit (sretPtr + 16#64) 2 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (sretPtr + 16#64) ?_ ?_
  · rfl
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 16#64) .full _) ⊢
      (ptsToUninit sretPtr 8 ∗
       (ptsTo inPtr dqIn inBytes ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsTo (sretPtr + 16#64) .full _ ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr ?_ ?_
  · rfl
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact fromUtf8_err_finish _ herr

/-- `Err` exit (`blk 48`, `+0x1ec`). -/
theorem fromUtf8_v4_blk48
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (herr : Pure.Utf8ErrProp inBytes idx) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 48
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx)] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
  exact fromUtf8_v4_blk49 herr

/-- `Err` exit (`blk 51`, `+0x218`, truncated sequence). -/
theorem fromUtf8_v4_blk51
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr tabAddr e13 : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (herr : Pure.Utf8ErrProp inBytes idx) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 51
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 e13] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8V4Res]
  rw [ptsToUninit_24_split_8_8_2_6 sretPtr]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine Entails.trans (by sep_frame :
      (ptsTo inPtr dqIn inBytes ∗
       ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
       (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6)) ⊢
      (ptsToUninit (sretPtr + 8#64) 8 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (sretPtr + 8#64) ?_ ?_
  · rfl
  refine wpOps_skipPure rfl fun env2 henv2 => ?_
  v4_eval henv2
  rw [henv2]
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx)))) ⊢
      (ptsToUninit (sretPtr + 16#64) 2 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (sretPtr + 16#64) ?_ ?_
  · rfl
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 16#64) .full _) ⊢
      (ptsToUninit sretPtr 8 ∗
       (ptsTo inPtr dqIn inBytes ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsTo (sretPtr + 16#64) .full _ ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr ?_ ?_
  · rfl
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact fromUtf8_err_finish _ herr

/-- `Err` exit (`blk 53`, `+0x234`). -/
theorem fromUtf8_v4_blk53
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr tabAddr e13 : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (herr : Pure.Utf8ErrProp inBytes idx) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 53
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 e13] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8V4Res]
  rw [ptsToUninit_24_split_8_8_2_6 sretPtr]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine Entails.trans (by sep_frame :
      (ptsTo inPtr dqIn inBytes ∗
       ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
       (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6)) ⊢
      (ptsToUninit (sretPtr + 8#64) 8 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (sretPtr + 8#64) ?_ ?_
  · rfl
  refine wpOps_skipPure rfl fun env2 henv2 => ?_
  v4_eval henv2
  rw [henv2]
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx)))) ⊢
      (ptsToUninit (sretPtr + 16#64) 2 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (sretPtr + 16#64) ?_ ?_
  · rfl
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 16#64) .full _) ⊢
      (ptsToUninit sretPtr 8 ∗
       (ptsTo inPtr dqIn inBytes ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsTo (sretPtr + 16#64) .full _ ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr ?_ ?_
  · rfl
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact fromUtf8_err_finish _ herr

/-- `Err` exit (`blk 52`, `+0x230`). -/
theorem fromUtf8_v4_blk52
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (herr : Pure.Utf8ErrProp inBytes idx) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 52
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx)] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
  exact fromUtf8_v4_blk53 herr

/-- `Err` exit (`blk 54`, `+0x250`). -/
theorem fromUtf8_v4_blk54
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (herr : Pure.Utf8ErrProp inBytes idx) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 54
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 idx)] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8V4Res]
  rw [ptsToUninit_24_split_8_8_2_6 sretPtr]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine Entails.trans (by sep_frame :
      (ptsTo inPtr dqIn inBytes ∗
       ptsTo tabAddr .discarded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
       (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6)) ⊢
      (ptsToUninit (sretPtr + 8#64) 8 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (sretPtr + 8#64) ?_ ?_
  · rfl
  refine wpOps_skipPure rfl fun env2 henv2 => ?_
  v4_eval henv2
  rw [henv2]
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsToUninit (sretPtr + 16#64) 2 ∗ ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx)))) ⊢
      (ptsToUninit (sretPtr + 16#64) 2 ∗
       (ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (sretPtr + 16#64) ?_ ?_
  · rfl
  refine Entails.trans (by sep_frame :
      ((ptsTo inPtr dqIn inBytes ∗ ptsToUninit sretPtr 8 ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6) ∗
       ptsTo (sretPtr + 16#64) .full _) ⊢
      (ptsToUninit sretPtr 8 ∗
       (ptsTo inPtr dqIn inBytes ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 idx))) ∗
        ptsTo (sretPtr + 16#64) .full _ ∗
        ptsToUninit (sretPtr + 16#64 + 2#64) 6))) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ sretPtr ?_ ?_
  · rfl
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
  exact fromUtf8_err_finish _ herr

/-! ## 4. V4 3-Byte (`blk 46`) & 4-Byte (`blk 39`) Continuation Checks -/

/-- `blk 2` (`+0x28`): `x9 := x13 + 1; br blk 3`. -/
theorem fromUtf8_v4_blk2
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x10 x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {k : Nat}
    (hnext : fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 3
        (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length (k + 1))) :
    fromUtf8V4Res sretPtr inPtr tabAddr dqIn inBytes ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fromUtf8_l2 ab
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes)
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 2
        [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 inBytes.length), .int .w64 sretPtr,
         .int .w64 x10, .int .w64 x11, .int .w64 tabAddr, .int .w64 (BitVec.ofNat 64 k)] := by
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
  have hadd : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simpa [envGetList, envGet, fromUtf8LoopArgs, hadd] using hnext

/-- 4-byte continuation check (`blk 39`, `+0x184`): validates `inBytes[idx+2]` and `inBytes[idx+3]`. -/
theorem fromUtf8_v4_blk39
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x10 x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hlen : inBytes.length < 2 ^ 63)
    (hidx1 : idx + 1 < inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hpre4 : ∀ tail : List (BitVec 8),
      Pure.isUtf8 (inBytes.drop idx ++ tail) =
        match inBytes.drop (idx + 2) ++ tail with
        | [] => false
        | [_] => false
        | b2 :: b3 :: rest =>
            if Pure.isCont b2 && Pure.isCont b3 then Pure.isUtf8 rest else false)
    (hvalid4 : ∀ b2 b3 : BitVec 8, Pure.isCont b2 = true → Pure.isCont b3 = true →
      Pure.isUtf8 [inBytes[idx]'(by omega), inBytes[idx + 1]'hidx1, b2, b3] = true)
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
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 39
        (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length idx) := by
  have hadd2 : BitVec.ofNat 64 idx + 2#64 = BitVec.ofNat 64 (idx + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8LoopArgs]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  v4_term_simp
  rw [hadd2, utf8Bv64_ule_iff_nat (by omega) (by omega)]
  by_cases hge2 : inBytes.length ≤ idx + 2
  · simp only [hge2, decide_true, ↓reduceIte]
    have hdrop2 : inBytes.drop (idx + 2) = [] := List.drop_eq_nil_of_le hge2
    have herr : Pure.Utf8ErrProp inBytes idx :=
      Pure.utf8ErrProp_of_eof (by omega) (by omega) htk
        (by have := hpre4 []; rw [List.append_nil, List.append_nil, hdrop2] at this; exact this)
    exact fromUtf8_v4_blk51 herr
  · simp only [hge2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hidx2 : idx + 2 < inBytes.length := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux]
    refine wpOps_skipPure rfl fun env2 henv2 => ?_
    v4_eval henv2
    rw [henv2]
    refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes (idx + 2)
      [inBytes[idx + 2]'hidx2] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx2) ?_
    · rfl
    rw [utf8_val_decode_w8]
    refine wpOps_skipPure rfl fun env3 henv3 => ?_
    v4_eval henv3
    rw [henv3]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    rw [utf8_cmn41_gt_iff (inBytes[idx + 2]'hidx2)]
    cases hc2 : Pure.isCont (inBytes[idx + 2]'hidx2)
    · simp only [Bool.not_false, ↓reduceIte]
      have hdrop2 : inBytes.drop (idx + 2) =
          (inBytes[idx + 2]'hidx2) :: inBytes.drop (idx + 3) :=
        List.drop_eq_getElem_cons hidx2
      have herr : Pure.Utf8ErrProp inBytes idx := by
        apply Pure.utf8ErrProp_of_irrec (by omega) htk
        intro tail
        rw [hpre4 tail, hdrop2]
        simp only [List.cons_append]
        cases inBytes.drop (idx + 3) ++ tail <;> simp [hc2]
      exact fromUtf8_v4_blk48 herr
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hadd3 : BitVec.ofNat 64 idx + 3#64 = BitVec.ofNat 64 (idx + 3) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
      dsimp only [List.reverse, List.reverseAux]
      refine wpOps_skipPure rfl fun env4 henv4 => ?_
      v4_eval henv4
      rw [henv4]
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      v4_term_simp
      rw [hadd3, utf8Bv64_ule_iff_nat (by omega) (by omega)]
      by_cases hge3 : inBytes.length ≤ idx + 3
      · simp only [hge3, decide_true, ↓reduceIte]
        have hdrop2 : inBytes.drop (idx + 2) = [inBytes[idx + 2]'hidx2] := by
          rw [List.drop_eq_getElem_cons (h := hidx2), List.drop_eq_nil_of_le hge3]
        have herr : Pure.Utf8ErrProp inBytes idx :=
          Pure.utf8ErrProp_of_eof (by omega) (by omega) htk
            (by have := hpre4 []; rw [List.append_nil, List.append_nil, hdrop2] at this; exact this)
        exact fromUtf8_v4_blk51 herr
      · simp only [hge3, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hidx3 : idx + 3 < inBytes.length := by omega
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
        dsimp only [List.reverse, List.reverseAux]
        refine wpOps_skipPure rfl fun env5 henv5 => ?_
        v4_eval henv5
        rw [henv5]
        refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes (idx + 3)
          [inBytes[idx + 3]'hidx3] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx3) ?_
        · rfl
        rw [utf8_val_decode_w8]
        refine wpOps_skipPure rfl fun env6 henv6 => ?_
        v4_eval henv6
        rw [henv6]
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        v4_term_simp
        rw [utf8_cmn40_lt_iff (inBytes[idx + 3]'hidx3)]
        cases hc3 : Pure.isCont (inBytes[idx + 3]'hidx3)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
          dsimp only [List.reverse, List.reverseAux]
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
          have hdrop2 : inBytes.drop (idx + 2) =
              (inBytes[idx + 2]'hidx2) :: (inBytes[idx + 3]'hidx3) :: inBytes.drop (idx + 4) := by
            rw [List.drop_eq_getElem_cons (h := hidx2),
                List.drop_eq_getElem_cons (h := hidx3)]
          have herr : Pure.Utf8ErrProp inBytes idx := by
            apply Pure.utf8ErrProp_of_irrec (by omega) htk
            intro tail
            rw [hpre4 tail, hdrop2]
            simp only [List.cons_append, hc2, hc3]
            rfl
          exact fromUtf8_v4_blk54 herr
        · simp only [↓reduceIte]
          have htk4 : Pure.isUtf8 (inBytes.take (idx + 4)) = true := by
            apply Pure.isUtf8_take_step htk
            have h4 : (inBytes.drop idx).take 4 =
                [inBytes[idx]'(by omega), inBytes[idx + 1]'hidx1,
                 inBytes[idx + 2]'hidx2, inBytes[idx + 3]'hidx3] := by
              rw [List.drop_eq_getElem_cons (h := (by omega : idx < inBytes.length)),
                  List.drop_eq_getElem_cons (h := hidx1),
                  List.drop_eq_getElem_cons (h := hidx2),
                  List.drop_eq_getElem_cons (h := hidx3)]
              rfl
            rw [h4]
            exact hvalid4 _ _ hc2 hc3
          exact fromUtf8_v4_blk2
            (hnext (idx + 4) (by omega) (by omega) htk4)

/-- 3-byte continuation check (`blk 46`, `+0x1d4`): validates `inBytes[idx+2]`. -/
theorem fromUtf8_v4_blk46
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sretPtr inPtr x10 x11 tabAddr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hlen : inBytes.length < 2 ^ 63)
    (hidx1 : idx + 1 < inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hpre3 : ∀ tail : List (BitVec 8),
      Pure.isUtf8 (inBytes.drop idx ++ tail) =
        match inBytes.drop (idx + 2) ++ tail with
        | [] => false
        | b2 :: rest => if Pure.isCont b2 then Pure.isUtf8 rest else false)
    (hvalid3 : ∀ b2 : BitVec 8, Pure.isCont b2 = true →
      Pure.isUtf8 [inBytes[idx]'(by omega), inBytes[idx + 1]'hidx1, b2] = true)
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
        (fromUtf8V4Post sretPtr inPtr dqIn inBytes) onExit 46
        (fromUtf8LoopArgs inPtr sretPtr x10 x11 tabAddr inBytes.length idx) := by
  have hadd2 : BitVec.ofNat 64 idx + 2#64 = BitVec.ofNat 64 (idx + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, fromUtf8LoopArgs]
  refine wpOps_skipPure rfl fun env1 henv1 => ?_
  v4_eval henv1
  rw [henv1]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  v4_term_simp
  rw [hadd2, utf8Bv64_ule_iff_nat (by omega) (by omega)]
  by_cases hge2 : inBytes.length ≤ idx + 2
  · simp only [hge2, decide_true, ↓reduceIte]
    have hdrop2 : inBytes.drop (idx + 2) = [] := List.drop_eq_nil_of_le hge2
    have herr : Pure.Utf8ErrProp inBytes idx :=
      Pure.utf8ErrProp_of_eof (by omega) (by omega) htk
        (by have := hpre3 []; rw [List.append_nil, List.append_nil, hdrop2] at this; exact this)
    exact fromUtf8_v4_blk51 herr
  · simp only [hge2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hidx2 : idx + 2 < inBytes.length := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
    dsimp only [List.reverse, List.reverseAux]
    refine wpOps_skipPure rfl fun env2 henv2 => ?_
    v4_eval henv2
    rw [henv2]
    refine wpOps_cons_load_ro_erased _ _ _ _ .w8 _ _ _ _ _ inPtr dqIn inBytes (idx + 2)
      [inBytes[idx + 2]'hidx2] ?_ (by simp [MemW.bytes]; omega) (utf8ReadSlice_one_getElem hidx2) ?_
    · rfl
    rw [utf8_val_decode_w8]
    refine wpOps_skipPure rfl fun env3 henv3 => ?_
    v4_eval henv3
    rw [henv3]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    v4_term_simp
    rw [utf8_cmn41_gt_iff (inBytes[idx + 2]'hidx2)]
    cases hc2 : Pure.isCont (inBytes[idx + 2]'hidx2)
    · simp only [Bool.not_false, ↓reduceIte]
      have hdrop2 : inBytes.drop (idx + 2) =
          (inBytes[idx + 2]'hidx2) :: inBytes.drop (idx + 3) :=
        List.drop_eq_getElem_cons hidx2
      have herr : Pure.Utf8ErrProp inBytes idx := by
        apply Pure.utf8ErrProp_of_irrec (by omega) htk
        intro tail
        rw [hpre3 tail, hdrop2]
        simp only [List.cons_append, hc2]
        rfl
      exact fromUtf8_v4_blk48 herr
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have htk3 : Pure.isUtf8 (inBytes.take (idx + 3)) = true := by
        apply Pure.isUtf8_take_step htk
        have h3 : (inBytes.drop idx).take 3 =
            [inBytes[idx]'(by omega), inBytes[idx + 1]'hidx1, inBytes[idx + 2]'hidx2] := by
          rw [List.drop_eq_getElem_cons (h := (by omega : idx < inBytes.length)),
              List.drop_eq_getElem_cons (h := hidx1),
              List.drop_eq_getElem_cons (h := hidx2)]
          rfl
        rw [h3]
        exact hvalid3 _ hc2
      exact fromUtf8_v4_blk2
        (hnext (idx + 3) (by omega) (by omega) htk3)

end VerifiedLibraries.RustStd

end
