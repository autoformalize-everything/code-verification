/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.UnixStdoutV4
import VerifiedLibraries.RustStd.Proofs.Io.UnixStdoutV4Wp
import VerifiedLibraries.RustStd.Proofs.Io.UnixStdoutWriteAllV4

/-!
# `<unix::Stdout as Write>::write_all` & `BufWriter<StdoutRaw>::flush_buf` (`Io.UnixStdout`)

Verifies the two low-level standard-output flushing routines in `VerifiedLibraries/RustStd`
using ProofLib V4 (`NoTpidr` + live-only veneers + `gotRefs`):
1. `_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_`
   (`unixStdoutWriteAllSpec`): writes `bs` (`bs.length < syscallErrThreshold.toNat`, handling both
   `bs = []` and multi-chunk `MAX_RW_COUNT`-clamped partial writes for `0 < bs.length`) to
   `stdoutStream` and returns `x0 = 0#64` (`Ok(())`).
2. `_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_`
   (`bufWriterFlushBufSpec`): flushes the buffered slice `bufBytes` (both the general multi-chunk
   loop `buf_writer_flush_buf_gen_atom_ok` and the single-`write` `cap.toNat ≤ MAX_RW_COUNT` form
   `buf_writer_flush_buf_atom_ok`) to `stdoutStream`, resets `self.len := 0#64`, recombines the heap
   buffer back into `ptsToUninit bufPtr cap.toNat`, and returns `x0 = 0#64` (`Ok(())`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Io.UnixStdoutV4
open VerifiedLibraries.RustStd.Io.UnixStdoutV4Wp
open VerifiedLibraries.RustStd.Io.UnixStdoutWriteAllV4

/-- Symbol name of `core::io::error::os_functions::OS_FUNCTIONS` (GOT-loaded in `unix::Stdout::write_all`). -/
abbrev osFunctionsSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS"

/-! ## Shared `BufWriter<StdoutRaw>` / `LineWriter<StdoutRaw>` Spatial Layout -/

/-- The 25 active bytes of `BufWriter<StdoutRaw>` / `LineWriter<StdoutRaw>` at `bwPtr`
    (`bwPtr = stdoutGlobalAddr pl + 24#64` inside `STDOUT`):
    `[+0x00] = cap`, `[+0x08] = bufPtr`, `[+0x10] = bufBytes.length`, `[+0x18] = panicked (0#8)`. -/
@[expose] def bufWriterStdoutFields (bwPtr cap bufPtr : BitVec 64) (bufLen : Nat) : SepProp :=
  ptsToU64 bwPtr .full cap ∗
  ptsToU64 (bwPtr + 0x8#64) .full bufPtr ∗
  ptsToU64 (bwPtr + 0x10#64) .full (BitVec.ofNat 64 bufLen) ∗
  ptsToU8 (bwPtr + 0x18#64) .full 0#8

/-- Heap buffer ownership for `BufWriter<StdoutRaw>` / `LineWriter<StdoutRaw>`:
    `bufBytes` at `[bufPtr .. bufPtr + bufBytes.length)` followed by
    `cap.toNat - bufBytes.length` uninitialized bytes. -/
@[expose] def bufWriterStdoutBuf (cap bufPtr : BitVec 64) (bufBytes : List (BitVec 8)) : SepProp :=
  ptsTo bufPtr .full bufBytes ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length)

/-! ## Shared V4 / Calling-Convention Helpers -/

private theorem readArgs_cc1_1 (rb : MachineRegs) :
    readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem readRets_cc1_1 (rb : MachineRegs) :
    readCallConvRets cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem readArgs_cc2_1 (rb : MachineRegs) :
    readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem readRets_cc2_1 (rb : MachineRegs) :
    readCallConvRets cc2_1 rb = [.int .w64 rb.x0] := rfl

private theorem readArgs_cc3_1 (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl

private theorem readRets_cc3_1 (rb : MachineRegs) :
    readCallConvRets cc3_1 rb = [.int .w64 rb.x0] := rfl

private theorem abiCallOk_of_pers_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => P ∗ spec.pre rb
        post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => Reaches.dupl_pers ?_
  have hdup : (ctx ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ (P ∗ spec.pre rb)) :=
    Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hP (Entails.refl _))) (by sep_perm)
  exact Reaches.mono_pre hdup (hok rb spec.stackNeed hsp (Nat.le_refl _))

private theorem got_page_plus_lo (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a :=
  pageOf_add_lo12Mask a

private theorem wpOps_cons_load_erased_val
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem wpOps_cons_call_erased_frame
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P0 Frame : SepProp}
    (hArgs : envGetList env argVars = args)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P0 ⊢ spec.pre args ∗ Frame)
    (hRest : ∀ retVals : List Val,
      (Frame ∗ spec.post args retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    P0 ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := onExit) (F := Frame) (spec := spec) hCall ?_ ?_
  · change P0 ⊢ spec.pre (envGetList env argVars) ∗ Frame
    rw [hArgs]; exact hPre
  · intro retVals
    change (spec.post (envGetList env argVars) retVals ∗ Frame) ⊢ _
    rw [hArgs]
    exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hRest retVals)

private theorem frame_pure_elim {F R G : SepProp} {p : Prop}
    (h : p → (F ∗ R) ⊢ G) : (F ∗ ⌜p⌝ ∗ R) ⊢ G :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem write_v4_spec_of_abi
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hpos : 0 < bs.length) (hlen_err : bs.length < syscallErrThreshold.toNat)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq bs outBytes)) :
    let v4Spec : V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args.length = 3 ∧
            (args.getD 0 default).as64 = 1#64 ∧
            (args.getD 2 default).as64 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo (args.getD 1 default).as64 dq bs ∗
          stdoutStream outBytes
        post := fun args rets =>
          let n := min bs.length MAX_RW_COUNT
          ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
          ptsTo (args.getD 1 default).as64 dq bs ∗
          stdoutStream (outBytes ++ bs.take n) }
    ctx ⊢ FnSpecAt onExit (pl.symAddr "write")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 32 .sysv) v4Spec) := by
  intro v4Spec
  have hlen_u64 : bs.length < 2 ^ 64 := by
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) rfl (Nat.le_refl 32) ?_ ?_ hwrite
  · intro rb
    rw [readArgs_cc3_1]
    dsimp only [v4Spec, muslStdoutWriteSpec, List.length_cons, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    refine pure_sepConj_elim_left fun ⟨_, hx0, hx2⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine sepConj_mono_left _ (pure_intro ⟨?_, ?_, ?_, ?_⟩)
    · rw [hx0]; decide
    · rw [hx2, hlen_toNat]
    · rw [hx2]; exact BitVec.lt_def.mpr (by rw [hlen_toNat]; exact hlen_err)
    · intro hnil; rw [hnil] at hpos; exact absurd rfl (Nat.ne_of_gt hpos)
  · intro rb rb'
    rw [readArgs_cc3_1, readRets_cc3_1]
    dsimp only [v4Spec, muslStdoutWriteSpec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    refine pure_sepConj_elim_left fun hx0' => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    exact sepConj_mono_left _ (pure_intro (by rw [hx0']))

/-! ## 1. `<unix::Stdout as Write>::write_all` -/

/-- Contract for `<std::sys::stdio::unix::Stdout as std::io::Write>::write_all`:
    note `unix::Stdout` is a ZST, so `(x0, x1) = (bufPtr, bs.length)`. -/
@[expose] def unixStdoutWriteAllSpec (bufPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsTo bufPtr dq bs ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo bufPtr dq bs ∗
    stdoutStream (outBytes ++ bs)

#derive_abi_frames unixStdoutWriteAllSpec

private theorem write_all_blk8_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (Q : SepProp) :
    (allocaRes unix_stdout_write_all_l2.allocas ab ∗ Q) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg unix_stdout_write_all_l2 ab
        (fun rets => |==> (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗ Q))
        (fun rets => |==> (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗ Q))
        (fun out _ => onExit out) 8 [] := by
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  refine Entails.trans ?_ (bupd_intro _)
  have hp : (emp : SepProp) ⊢ ⌜True⌝ := pure_intro trivial
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine Entails.trans (sepConj_mono_left _ hp) ?_
  sep_perm

private theorem write_all_loop_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (bufPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hlen_err : bs.length < syscallErrThreshold.toNat)
    (writeSpec : ∀ (acc rem : List (BitVec 8)), acc ++ rem = bs → 0 < rem.length → V4CallSpec SepProp)
    (hCallWrite : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bs) (hpos : 0 < rem.length),
      envCtx.calls 0 (ccId_gpr 3 1) (writeSpec acc rem hsp hpos))
    (hWritePre : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bs) (hpos : 0 < rem.length),
      (ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem ∗ stdoutStream (outBytes ++ acc)) ⊢
        (writeSpec acc rem hsp hpos).pre
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)])
    (hWritePost : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bs) (hpos : 0 < rem.length)
        (rets : List Val),
      (writeSpec acc rem hsp hpos).post
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)] rets ⊢
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT))]⌝ ∗
        ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem ∗
        stdoutStream ((outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT)))
    (fuel : Nat) (acc rem : List (BitVec 8))
    (hbs_split : acc ++ rem = bs) (hrem_pos : 0 < rem.length) (hfuel : rem.length ≤ fuel) :
    (allocaRes unix_stdout_write_all_l2.allocas ab ∗
     ptsTo bufPtr dq acc ∗
     ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem ∗
     stdoutStream (outBytes ++ acc)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg unix_stdout_write_all_l2 ab
        (fun rets => |==> (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ bs)))
        (fun rets => |==> (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ bs)))
        (fun out _ => onExit out) 3
        [.int .w64 (envCtx.symAddr 1),
         .int .w64 (BitVec.ofNat 64 rem.length),
         .int .w64 (bufPtr + BitVec.ofNat 64 acc.length)] := by
  induction fuel generalizing acc rem with
  | zero => exact absurd hrem_pos (Nat.not_lt_of_ge hfuel)
  | succ fuel ih =>
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have hmax : MAX_RW_COUNT = 0x7ffff000 := by decide
    have hlen_u64 : bs.length < 2 ^ 64 := by
      have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
      omega
    have hacc_rem_len : acc.length + rem.length = bs.length := by
      have := congrArg List.length hbs_split; simpa [List.length_append] using this
    have hrem_u64 : rem.length < 2 ^ 64 := by omega
    have hrem_toNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_u64]
    let nw : Nat := min rem.length MAX_RW_COUNT
    have hnw_pos : 0 < nw := by omega
    have hnw_le : nw ≤ rem.length := Nat.min_le_left _ _
    have hnw_u64 : nw < 2 ^ 64 := by omega
    have hnw_toNat : (BitVec.ofNat 64 nw).toNat = nw := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw_u64]
    -- Block 3: call `write(1, bufPtr + acc.length, rem.length)`
    wp_erased_enter
    wp_erased_pure
    refine wpOps_cons_call_erased_frame
      (args := [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
        .int .w64 (BitVec.ofNat 64 rem.length)])
      (spec := writeSpec acc rem hbs_split hrem_pos)
      (Frame := allocaRes unix_stdout_write_all_l2.allocas ab ∗ ptsTo bufPtr dq acc)
      ?_ (hCallWrite acc rem hbs_split hrem_pos) ?_ ?_
    · dsimp only [envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [BitVec.zero_or]
    · exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (hWritePre acc rem hbs_split hrem_pos))
    intro retVals
    refine Entails.trans
      (sepConj_mono_right _ (hWritePost acc rem hbs_split hrem_pos retVals)) ?_
    refine frame_pure_elim fun hret => ?_
    subst hret
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hnw_add1_ne : (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT) + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have hv := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, hnw_toNat] at hv
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [h1, h0, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by
      dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact hnw_add1_ne) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    -- Block 4: check `nw == 0`
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hnw_ne0 : (BitVec.ofNat 64 nw == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have hv := congrArg BitVec.toNat h
      rw [hnw_toNat] at hv
      exact absurd hv (Nat.ne_of_gt hnw_pos)
    refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by
      dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact hnw_ne0) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    -- Block 5: compute `rem.length - nw` and check `rem.length <ᵤ nw` (false)
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hnot_ult : (BitVec.ult (BitVec.ofNat 64 rem.length) (BitVec.ofNat 64 nw)) = false := by
      simp only [BitVec.ult, hrem_toNat, hnw_toNat, decide_eq_false_iff_not, Nat.not_lt]
      exact hnw_le
    refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by
      dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact hnot_ult) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hsub_eq : BitVec.ofNat 64 rem.length - BitVec.ofNat 64 (min rem.length MAX_RW_COUNT) =
        BitVec.ofNat 64 (rem.length - nw) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hrem_toNat, hnw_toNat, BitVec.toNat_ofNat]
      omega
    -- Block 6: advance pointer & jump to Block 2
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [BitVec.zero_or, hsub_eq]
    -- Block 2: check `rem.length - nw == 0`
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    by_cases hdone : rem.length ≤ MAX_RW_COUNT
    · have hnw_eq : nw = rem.length := Nat.min_eq_left hdone
      have hrem_zero : rem.length - nw = 0 := by omega
      refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by
        dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
        change (BitVec.ofNat 64 (rem.length - nw) == 0#64) = true
        simp only [hrem_zero, beq_self_eq_true]) ?_
      dsimp only [envGetList, List.map]
      have htake_all : rem.take nw = rem := by rw [hnw_eq]; exact List.take_length
      have hrejoin : ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem =
          ptsTo bufPtr dq bs := by
        rw [← ptsTo_append (by omega), hbs_split]
      have hout_eq : (outBytes ++ acc) ++ rem.take nw = outBytes ++ bs := by
        rw [htake_all, List.append_assoc, hbs_split]
      refine Entails.trans ?_
        (write_all_blk8_wp onExit envCtx cfg ab (ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ bs)))
      rw [← hrejoin, ← hout_eq]
      sep_perm
    · have hrem_gt : MAX_RW_COUNT < rem.length := Nat.lt_of_not_ge hdone
      have hrem'_pos : 0 < rem.length - nw := by omega
      have hrem'_ne0 : (BitVec.ofNat 64 (rem.length - nw) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv
        exact absurd hv (Nat.ne_of_gt hrem'_pos)
      refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by
        dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
        exact hrem'_ne0) ?_
      dsimp only [envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      let acc' : List (BitVec 8) := acc ++ rem.take nw
      let rem' : List (BitVec 8) := rem.drop nw
      have htake_len : (rem.take nw).length = nw := List.length_take_of_le hnw_le
      have hacc'_len : acc'.length = acc.length + nw := by
        simp [acc', List.length_append, htake_len]
      have hrem'_len : rem'.length = rem.length - nw := List.length_drop
      have hbs'_split : acc' ++ rem' = bs := by
        simp only [acc', rem', List.append_assoc, List.take_append_drop, hbs_split]
      have hptr_eq : bufPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 nw =
          bufPtr + BitVec.ofNat 64 acc'.length := by
        rw [hacc'_len, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsplit_pts :
          ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem =
          ptsTo bufPtr dq acc' ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc'.length) dq rem' := by
        have hrem_split : rem = rem.take nw ++ rem' := (List.take_append_drop nw rem).symm
        calc ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem
            = ptsTo bufPtr dq acc ∗ (ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq (rem.take nw) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 nw) dq rem') := by
              have h1 : ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq (rem.take nw ++ rem') =
                  ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq (rem.take nw) ∗
                  ptsTo (bufPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 (rem.take nw).length) dq rem' :=
                ptsTo_append (by rw [htake_len, hrem'_len]; omega)
              rw [← hrem_split, htake_len] at h1
              rw [h1]
          _ = (ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq (rem.take nw)) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 acc'.length) dq rem' := by
              rw [hptr_eq, sepConj_assoc]
          _ = ptsTo bufPtr dq acc' ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc'.length) dq rem' := by
              rw [← ptsTo_append (by rw [htake_len]; omega)]
      have hIh := ih acc' rem' hbs'_split (by omega) (by omega)
      rw [← hrem'_len, hptr_eq]
      refine Entails.trans ?_ hIh
      have hout_eq : outBytes ++ acc ++ rem.take nw = outBytes ++ acc' := List.append_assoc _ _ _
      rw [← hout_eq, ← sepConj_assoc (ptsTo bufPtr dq acc'), ← hsplit_pts]
      sep_perm

private theorem unix_stdout_write_all_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (pl : LinkPlacement)
    (bufPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hlen_err : bs.length < syscallErrThreshold.toNat)
    (hSym3 : envCtx.symAddr 3 = pl.gotSlot (.sym osFunctionsSym false))
    (writeSpec : ∀ (acc rem : List (BitVec 8)), acc ++ rem = bs → 0 < rem.length → V4CallSpec SepProp)
    (hCallWrite : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bs) (hpos : 0 < rem.length),
      envCtx.calls 0 (ccId_gpr 3 1) (writeSpec acc rem hsp hpos))
    (hWritePre : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bs) (hpos : 0 < rem.length),
      (ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem ∗ stdoutStream (outBytes ++ acc)) ⊢
        (writeSpec acc rem hsp hpos).pre
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)])
    (hWritePost : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bs) (hpos : 0 < rem.length)
        (rets : List Val),
      (writeSpec acc rem hsp hpos).post
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)] rets ⊢
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT))]⌝ ∗
        ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem ∗
        stdoutStream ((outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT))) :
    (GotSlotFrozen pl (.sym osFunctionsSym false) ∗
     ptsTo bufPtr dq bs ∗
     stdoutStream outBytes ∗
     allocaRes unix_stdout_write_all_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg unix_stdout_write_all_l2 ab
        (fun rets => |==> (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ bs)))
        (fun rets => |==> (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ bs)))
        (fun out _ => onExit out)
        [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  have hlen_u64 : bs.length < 2 ^ 64 := by
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  dsimp only [wpFnTerm]
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  cases bs with
  | nil =>
    refine wpTerm_condBr_true_erased (A := arm64V4Arch) rfl ?_
    dsimp only [envGetList, List.map]
    simp only [List.append_nil]
    refine Entails.trans ?_
      (write_all_blk8_wp onExit envCtx cfg ab (ptsTo bufPtr dq [] ∗ stdoutStream outBytes))
    exact Entails.trans (by sep_perm)
      (sepConj_elim_left (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ptsTo bufPtr dq [] ∗ stdoutStream outBytes) _)
  | cons b bs' =>
    have hpos : 0 < (b :: bs').length := Nat.succ_pos _
    have hne0 : (BitVec.ofNat 64 (b :: bs').length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have hv := congrArg BitVec.toNat h
      rw [hlen_toNat] at hv
      change (b :: bs').length = 0 at hv
      omega
    refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by
      dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact hne0) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    -- Block 1: load GOT slot `OS_FUNCTIONS`, jump to Block 3
    wp_erased_enter
    wp_erased_pure
    dsimp only [GotSlotFrozen]
    refine wpOps_cons_load_erased_val
      (addr := pl.gotSlot (.sym osFunctionsSym false)) (dq := .discarded)
      (bs := Arm64.Obj.bytesLE 8 (pl.targetBase (.sym osFunctionsSym false)))
      ?_ (by simp [Arm64.Obj.bytesLE]) ?_
    · dsimp only [Val.as64, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      change (envCtx.symAddr 3 &&& 0xfffffffffffff000#64) + (envCtx.symAddr 3 &&& 0xfff#64) = _
      rw [hSym3, got_page_plus_lo]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [BitVec.zero_or]
    have hLoop := write_all_loop_v4_wp onExit envCtx cfg ab bufPtr dq (b :: bs') outBytes
      hlen_err writeSpec hCallWrite hWritePre hWritePost
      (b :: bs').length [] (b :: bs') rfl hpos (Nat.le_refl _)
    simp only [List.length_nil, BitVec.add_zero, ptsTo_nil, emp_sepConj, List.append_nil] at hLoop
    refine Entails.trans ?_ hLoop
    refine Entails.trans (by sep_perm)
      (sepConj_elim_left
        (allocaRes unix_stdout_write_all_l2.allocas ab ∗ ptsTo bufPtr dq (b :: bs') ∗ stdoutStream outBytes) _)

theorem unix_stdout_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false))
    (hven_write :
      pl.veneerAt
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
        0x64 = none)
    (hwrite :
      ∀ (s out : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq s out)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id)
      ctx
      (unixStdoutWriteAllSpec bufPtr dq bs outBytes) := by
  refine abiCallOk_of_pers_pre hgot ?_
  let writeSpecFn : ∀ (acc rem : List (BitVec 8)), acc ++ rem = bs → 0 < rem.length → V4CallSpec SepProp :=
    fun acc rem _ _ =>
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args.length = 3 ∧
            (args.getD 0 default).as64 = 1#64 ∧
            (args.getD 2 default).as64 = BitVec.ofNat 64 rem.length⌝ ∗
          ptsTo (args.getD 1 default).as64 dq rem ∗
          stdoutStream (outBytes ++ acc)
        post := fun args rets =>
          let n := min rem.length MAX_RW_COUNT
          ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
          ptsTo (args.getD 1 default).as64 dq rem ∗
          stdoutStream ((outBytes ++ acc) ++ rem.take n) }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        match s with
        | 1 => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381AtomId
        | 2 => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId
        | 3 => pl.gotSlot (.sym osFunctionsSym false)
        | _ => 0#64
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = ccId_gpr 3 1 ∧
        ∃ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bs) (hpos : 0 < rem.length),
          bs.length < syscallErrThreshold.toNat ∧ spec = writeSpecFn acc rem hsp hpos
      callsInd := fun _ _ _ => False }
  have hLower := unix_stdout_write_all_lower_l2 onExit pl ctx envCtx 32 32 (Nat.le_refl 32)
    hcode hgot hven_write
    (by
      intro spec ⟨_, _, acc, rem, hsp, hpos, hlen_err, hspec⟩
      subst hspec
      have hrem_err : rem.length < syscallErrThreshold.toNat := by
        have := congrArg List.length hsp; simp only [List.length_append] at this; omega
      exact ⟨rfl, write_v4_spec_of_abi dq rem (outBytes ++ acc) hpos hrem_err (hwrite rem (outBytes ++ acc))⟩)
    rfl rfl rfl
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          bs.length < syscallErrThreshold.toNat⌝ ∗
        GotSlotFrozen pl (.sym osFunctionsSym false) ∗
        ptsTo bufPtr dq bs ∗
        stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo bufPtr dq bs ∗
        stdoutStream (outBytes ++ bs) }
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq (v4Spec := v4Spec) (Nat.le_refl 144)
    ?_ ?_ hLower ?_
  · intro rb
    rw [readArgs_cc2_1]
    dsimp only [unixStdoutWriteAllSpec, v4Spec]
    refine Entails.trans
      (Q := ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        (GotSlotFrozen pl (.sym osFunctionsSym false) ∗ ptsTo bufPtr dq bs ∗ stdoutStream outBytes))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hx0, hx1, _, hlen_err⟩ => ?_)
    rw [hx0, hx1]
    have hp : (emp : SepProp) ⊢
        ⌜([.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bs.length)] : List Val) =
          [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          bs.length < syscallErrThreshold.toNat⌝ :=
      pure_intro ⟨rfl, hlen_err⟩
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine Entails.trans (sepConj_mono_left _ hp) ?_
    sep_perm
  · intro rb rb'
    rw [readRets_cc2_1]
    dsimp only [unixStdoutWriteAllSpec, v4Spec]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0' : rb'.x0 = 0#64 := by
      have h := List.cons.inj hret
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    exact sepConj_mono_left _ (pure_intro hx0')
  · intro args ab
    dsimp only [v4Spec]
    refine Entails.trans
      (Q := ⌜args = [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          bs.length < syscallErrThreshold.toNat⌝ ∗
        (GotSlotFrozen pl (.sym osFunctionsSym false) ∗ ptsTo bufPtr dq bs ∗
          stdoutStream outBytes ∗ allocaRes unix_stdout_write_all_l2.allocas ab))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hargs, hlen_err⟩ => ?_)
    subst hargs
    have hWp := unix_stdout_write_all_v4_wp onExit envCtx { tlsBase := 0#64 } ab pl
      bufPtr dq bs outBytes hlen_err rfl writeSpecFn
      (fun acc rem hsp hpos => ⟨rfl, rfl, acc, rem, hsp, hpos, hlen_err, rfl⟩)
      (fun acc rem hsp hpos => by
        dsimp only [writeSpecFn, List.length_cons, List.length_nil, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
        exact sepConj_mono_left _ (pure_intro ⟨rfl, rfl, rfl⟩))
      (fun acc rem hsp hpos rets => by
        dsimp only [writeSpecFn, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Val.as64]
        exact Entails.refl _)
    exact Entails.trans (by sep_perm) hWp

@[fn_spec "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_"]
theorem unix_stdout_write_all_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym :
      pl.symAddr
        "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_" =
      pl.atomAddr
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false))
    (hven_write :
      pl.veneerAt
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
        0x64 = none)
    (hwrite :
      ∀ (s out : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq s out)) :
    AbiCallOk onExit
      (pl.symAddr
        "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_")
      ctx
      (unixStdoutWriteAllSpec bufPtr dq bs outBytes) := by
  rw [hsym]
  exact unix_stdout_write_all_atom_ok bufPtr dq bs outBytes hcode hgot hven_write hwrite

/-! ## 2. `BufWriter<StdoutRaw>::flush_buf` -/

/-- Contract for `BufWriter<StdoutRaw>::flush_buf(self = bwPtr)`:
    flushes `bufBytes` (`bufBytes.length ≤ cap.toNat < syscallErrThreshold.toNat`) to `stdoutStream`,
    resets `self.len := 0`, recombines the heap buffer into `ptsToUninit bufPtr cap.toNat`,
    and returns `x0 = 0#64` (`Ok(())`). -/
@[expose] def bufWriterFlushBufSpec (bwPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = bwPtr ∧
      bwPtr.toNat % 8 = 0 ∧
      bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
      bufBytes.length ≤ cap.toNat ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat⌝ ∗
    bufWriterStdoutFields bwPtr cap bufPtr bufBytes.length ∗
    bufWriterStdoutBuf cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
    ptsToUninit bufPtr cap.toNat ∗
    stdoutStream (outBytes ++ bufBytes)

#derive_abi_frames bufWriterFlushBufSpec

private theorem memmove_nil_v4_spec_of_abi
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] [])) :
    let v4Spec : V4CallSpec SepProp :=
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args.length = 3 ∧ (args.getD 2 default).as64 = 0#64⌝
        post := fun args rets =>
          ⌜rets = [.int .w64 (args.getD 0 default).as64]⌝ }
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) v4Spec) := by
  intro v4Spec
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) rfl (Nat.le_refl 0) ?_ ?_ hmemmove
  · intro rb
    rw [readArgs_cc3_1]
    dsimp only [v4Spec, memmoveSpec, memcpySpec, List.length_cons, List.length_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
    refine pure_elim fun ⟨_, hx2⟩ => ?_
    simp only [ptsTo_nil, sepConj_emp, hx2]
    exact pure_intro ⟨rfl, rfl, Nat.le_of_lt rb.x0.isLt, Nat.le_of_lt rb.x1.isLt⟩
  · intro rb rb'
    rw [readArgs_cc3_1, readRets_cc3_1]
    dsimp only [v4Spec, memmoveSpec, memcpySpec, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.as64]
    simp only [ptsTo_nil, emp_sepConj]
    refine pure_elim fun hx0' => pure_intro (by rw [hx0'])

private theorem buf_writer_flush_buf_v4_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : ∀ (acc rem : List (BitVec 8)), acc ++ rem = bufBytes → 0 < rem.length →
      (acc = [] ∨ MAX_RW_COUNT < bufBytes.length) →
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full rem (outBytes ++ acc)))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] [])) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) := by
  let writeSpecFn : ∀ (acc rem : List (BitVec 8)), acc ++ rem = bufBytes → 0 < rem.length →
      (acc = [] ∨ MAX_RW_COUNT < bufBytes.length) → V4CallSpec SepProp :=
    fun acc rem _ _ _ =>
      { cc := ccId_gpr 3 1
        pre := fun args =>
          ⌜args.length = 3 ∧
            (args.getD 0 default).as64 = 1#64 ∧
            (args.getD 2 default).as64 = BitVec.ofNat 64 rem.length⌝ ∗
          ptsTo (args.getD 1 default).as64 .full rem ∗
          stdoutStream (outBytes ++ acc)
        post := fun args rets =>
          let n := min rem.length MAX_RW_COUNT
          ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
          ptsTo (args.getD 1 default).as64 .full rem ∗
          stdoutStream ((outBytes ++ acc) ++ rem.take n) }
  let memmoveV4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args.length = 3 ∧ (args.getD 2 default).as64 = 0#64⌝
      post := fun args rets =>
        ⌜rets = [.int .w64 (args.getD 0 default).as64]⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 2 then pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId else 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccId_gpr 3 1 ∧
          ∃ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bufBytes) (hpos : 0 < rem.length)
            (hg : acc = [] ∨ MAX_RW_COUNT < bufBytes.length),
            bufBytes.length < syscallErrThreshold.toNat ∧ spec = writeSpecFn acc rem hsp hpos hg) ∨
        (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ spec = memmoveV4Spec)
      callsInd := fun _ _ _ => False }
  have hLower := buf_writer_flush_buf_lower_l2 onExit pl ctx envCtx 32 32 0
    (Nat.le_refl 32) (Nat.zero_le 32) hcode hven_write hven_memmove
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, acc, rem, hsp, hpos, hg, hlen_err, hspec⟩ | ⟨h01, _⟩
      · subst hspec
        have hrem_err : rem.length < syscallErrThreshold.toNat := by
          have := congrArg List.length hsp; simp only [List.length_append] at this; omega
        exact ⟨rfl, write_v4_spec_of_abi .full rem (outBytes ++ acc) hpos hrem_err (hwrite acc rem hsp hpos hg)⟩
      · exact absurd h01 (by decide))
    (by
      intro spec hcall
      rcases hcall with ⟨h10, _⟩ | ⟨_, _, hspec⟩
      · exact absurd h10 (by decide)
      · subst hspec; exact ⟨rfl, memmove_nil_v4_spec_of_abi hmemmove⟩)
    rfl
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        ⌜args = [.int .w64 bwPtr] ∧
          bufBytes.length ≤ cap.toNat ∧
          cap.toNat < syscallErrThreshold.toNat⌝ ∗
        ptsToU64 bwPtr .full cap ∗
        ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
        ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
        ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
        ptsTo bufPtr .full bufBytes ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) ∗
        stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 bwPtr .full cap ∗
        ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
        ptsToU64 (bwPtr + 16#64) .full 0#64 ∗
        ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
        ptsToUninit bufPtr cap.toNat ∗
        stdoutStream (outBytes ++ bufBytes) }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec) (Nat.le_refl 144)
    ?_ ?_ hLower ?_
  · intro rb
    rw [readArgs_cc1_1]
    dsimp only [bufWriterFlushBufSpec, bufWriterStdoutFields, bufWriterStdoutBuf, v4Spec]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _, hlen_le_cap, _, hcap_err⟩ => ?_
    rw [hx0]
    have hp : (emp : SepProp) ⊢
        ⌜([.int .w64 bwPtr] : List Val) = [.int .w64 bwPtr] ∧
          bufBytes.length ≤ cap.toNat ∧ cap.toNat < syscallErrThreshold.toNat⌝ :=
      pure_intro ⟨rfl, hlen_le_cap, hcap_err⟩
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine Entails.trans (sepConj_mono_left _ hp) ?_
    sep_perm
  · intro rb rb'
    rw [readRets_cc1_1]
    dsimp only [bufWriterFlushBufSpec, bufWriterStdoutFields, v4Spec]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0' : rb'.x0 = 0#64 := by
      have h := List.cons.inj hret
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine Entails.trans (sepConj_mono_left _ (pure_intro hx0')) ?_
    sep_perm
  · intro args ab _
    dsimp only [v4Spec]
    refine Entails.trans
      (Q := ⌜args = [.int .w64 bwPtr] ∧ bufBytes.length ≤ cap.toNat ∧
          cap.toNat < syscallErrThreshold.toNat⌝ ∗
        (ptsToU64 bwPtr .full cap ∗
         ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
         ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
         ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
         ptsTo bufPtr .full bufBytes ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) ∗
         stdoutStream outBytes ∗
         allocaRes buf_writer_flush_buf_l2.allocas ab))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hargs, hlen_le_cap, hcap_err⟩ => ?_)
    subst hargs
    have hlen_err : bufBytes.length < syscallErrThreshold.toNat :=
      Nat.lt_of_le_of_lt hlen_le_cap hcap_err
    have hWp := buf_writer_flush_buf_v4_wp onExit envCtx { tlsBase := 0#64 } ab
      bwPtr cap bufPtr bufBytes outBytes hlen_le_cap hcap_err writeSpecFn
      (fun acc rem hsp hpos hg => Or.inl ⟨rfl, rfl, acc, rem, hsp, hpos, hg, hlen_err, rfl⟩)
      (fun acc rem hsp hpos hg => by
        dsimp only [writeSpecFn, List.length_cons, List.length_nil, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
        exact sepConj_mono_left _ (pure_intro ⟨rfl, rfl, rfl⟩))
      (fun acc rem hsp hpos hg rets => by
        dsimp only [writeSpecFn, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Val.as64]
        exact Entails.refl _)
      memmoveV4Spec (Or.inr ⟨rfl, rfl, rfl⟩)
      (by
        dsimp only [memmoveV4Spec, List.length_cons, List.length_nil, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]
        exact pure_intro ⟨rfl, rfl⟩)
      (fun rets => by
        dsimp only [memmoveV4Spec, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Val.as64]
        exact Entails.refl _)
    exact Entails.trans (by sep_perm) hWp

theorem buf_writer_flush_buf_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : ∀ (s out : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full s out))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] [])) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) :=
  buf_writer_flush_buf_v4_core bwPtr cap bufPtr bufBytes outBytes
    hcode hven_write hven_memmove (fun acc rem _ _ _ => hwrite rem (outBytes ++ acc)) hmemmove

theorem buf_writer_flush_buf_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full bufBytes outBytes))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] []))
    (hcap_max : cap.toNat ≤ MAX_RW_COUNT := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) := by
  by_cases hlen : bufBytes.length ≤ cap.toNat
  · refine buf_writer_flush_buf_v4_core bwPtr cap bufPtr bufBytes outBytes
      hcode hven_write hven_memmove ?_ hmemmove
    intro acc rem hsp _ hg
    rcases hg with rfl | hgt
    · simp only [List.nil_append] at hsp
      subst hsp
      simpa only [List.append_nil] using hwrite
    · exact absurd hgt (Nat.not_lt_of_ge (Nat.le_trans hlen hcap_max))
  · refine AbiCallOk.of_exact_stack fun rb _ => ?_
    dsimp only [bufWriterFlushBufSpec]
    refine Reaches.mono_pre (P' := ⌜rb.x0 = bwPtr ∧ bwPtr.toNat % 8 = 0 ∧
        bwPtr.toNat + 25 ≤ 2 ^ 64 ∧ bufBytes.length ≤ cap.toNat ∧
        bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧ cap.toNat < syscallErrThreshold.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
          bufWriterStdoutFields bwPtr cap bufPtr bufBytes.length ∗
          bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream outBytes))
      (by sep_perm) ?_
    exact Reaches.pure_left fun ⟨_, _, _, hle, _, _⟩ => absurd hle hlen

@[fn_spec "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_"]
theorem buf_writer_flush_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr
      "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_" =
      pl.atomAddr
        rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full bufBytes outBytes))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] []))
    (hcap_max : cap.toNat ≤ MAX_RW_COUNT := by decide) :
    AbiCallOk onExit
      (pl.symAddr
        "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_")
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) := by
  rw [hsym]
  exact buf_writer_flush_buf_atom_ok bwPtr cap bufPtr bufBytes outBytes
    hcode hven_write hven_memmove hwrite hmemmove hcap_max

end VerifiedLibraries.RustStd
