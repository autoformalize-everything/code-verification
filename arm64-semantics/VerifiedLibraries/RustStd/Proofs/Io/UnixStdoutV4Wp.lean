/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdoutV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# V4 WP Proofs for `BufWriter<StdoutRaw>::flush_buf` (`Io.UnixStdoutV4Wp`)

Proves `wpFnTerm` directly against the kernel-checked L2 IR (`buf_writer_flush_buf_l2`),
handling both the empty-buffer early exit and the multi-chunk write loop + zero-length `memmove`
+ buffer reclamation into `ptsToUninit bufPtr cap.toNat`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.UnixStdoutV4Wp

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Io.UnixStdoutV4

private theorem wpOps_cons_store_full_erased_val
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp} {addr : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hOldLen : oldBs.length = w.bytes)
    (hVal : Val.encodeLE w (envGet env valVar) = newBs)
    (hRest : (F ∗ ptsTo addr .full newBs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_store_full_erased (A := arm64V4Arch) hAddr hOldLen (by
    rw [hVal]; exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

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

private theorem decode_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

private theorem flush_buf_to_uninit {cap bufPtr : BitVec 64} {bufBytes : List (BitVec 8)}
    (hlen : bufBytes.length ≤ cap.toNat) :
    (ptsTo bufPtr .full bufBytes ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length)) ⊢
      |==> ptsToUninit bufPtr cap.toNat := by
  have hcap64 : bufBytes.length + (cap.toNat - bufBytes.length) ≤ 2 ^ 64 := by
    have := cap.isLt
    omega
  have hsum : bufBytes.length + (cap.toNat - bufBytes.length) = cap.toNat := by omega
  conv => rhs; rw [← hsum, ptsToUninit_add hcap64]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bufBytes)) (bupd_frame_r _ _)

private theorem flush_buf_blk13_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (P Q : SepProp) (hUpd : P ⊢ |==> Q) :
    P ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg buf_writer_flush_buf_l2 ab
        (fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗ Q))
        (fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗ Q))
        (fun out _ => onExit out) 13 [.int .w64 0#64] := by
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  refine Entails.trans hUpd (bupd_mono ?_)
  have hPure : (emp : SepProp) ⊢ ⌜True⌝ := pure_intro trivial
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  exact sepConj_mono_left _ hPure

private theorem flush_buf_loop_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hlen_le_cap : bufBytes.length ≤ cap.toNat)
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (writeSpec : ∀ (acc rem : List (BitVec 8)), acc ++ rem = bufBytes → 0 < rem.length →
      (acc = [] ∨ MAX_RW_COUNT < bufBytes.length) → V4CallSpec SepProp)
    (hCallWrite : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bufBytes) (hpos : 0 < rem.length)
        (hg : acc = [] ∨ MAX_RW_COUNT < bufBytes.length),
      envCtx.calls 0 (ccId_gpr 3 1) (writeSpec acc rem hsp hpos hg))
    (hWritePre : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bufBytes) (hpos : 0 < rem.length)
        (hg : acc = [] ∨ MAX_RW_COUNT < bufBytes.length),
      (ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full rem ∗ stdoutStream (outBytes ++ acc)) ⊢
        (writeSpec acc rem hsp hpos hg).pre
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)])
    (hWritePost : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bufBytes) (hpos : 0 < rem.length)
        (hg : acc = [] ∨ MAX_RW_COUNT < bufBytes.length) (rets : List Val),
      (writeSpec acc rem hsp hpos hg).post
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)] rets ⊢
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT))]⌝ ∗
        ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full rem ∗
        stdoutStream ((outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT)))
    (memmoveSpec : V4CallSpec SepProp)
    (hCallMemmove : envCtx.calls 1 (ccId_gpr 3 1) memmoveSpec)
    (hMemmovePre : (emp : SepProp) ⊢
      memmoveSpec.pre [.int .w64 bufPtr, .int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length), .int .w64 0#64])
    (hMemmovePost : ∀ rets,
      memmoveSpec.post [.int .w64 bufPtr, .int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length), .int .w64 0#64] rets ⊢
      ⌜rets = [.int .w64 bufPtr]⌝)
    (fuel : Nat) (acc rem : List (BitVec 8))
    (hsplit : acc ++ rem = bufBytes)
    (hrem_pos : 0 < rem.length)
    (hfuel : rem.length ≤ fuel)
    (hguard : acc = [] ∨ MAX_RW_COUNT < bufBytes.length) :
    (ptsToU64 bwPtr .full cap ∗
     ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
     ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
     ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
     ptsTo bufPtr .full bufBytes ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) ∗
     stdoutStream (outBytes ++ acc)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg buf_writer_flush_buf_l2 ab
        (fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 bwPtr .full cap ∗
          ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
          ptsToU64 (bwPtr + 16#64) .full 0#64 ∗
          ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
          ptsToUninit bufPtr cap.toNat ∗
          stdoutStream (outBytes ++ bufBytes)))
        (fun rets => |==> (⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 bwPtr .full cap ∗
          ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
          ptsToU64 (bwPtr + 16#64) .full 0#64 ∗
          ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
          ptsToUninit bufPtr cap.toNat ∗
          stdoutStream (outBytes ++ bufBytes)))
        (fun out _ => onExit out) 3
        [.int .w64 bwPtr, .int .w64 (BitVec.ofNat 64 acc.length),
         .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufBytes.length), .int .w64 1#64] := by
  induction fuel generalizing acc rem with
  | zero => omega
  | succ fuel ih =>
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have hmax_pos : 0 < MAX_RW_COUNT := by decide
    have hacc_rem : acc.length + rem.length = bufBytes.length := by
      rw [← List.length_append, hsplit]
    have hlen_u64 : bufBytes.length < 2 ^ 64 := by
      have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
      omega
    have hacc_u64 : acc.length < 2 ^ 64 := by omega
    have hrem_u64 : rem.length < 2 ^ 64 := by omega
    have hlen_toNat : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
    have hacc_toNat : (BitVec.ofNat 64 acc.length).toNat = acc.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_u64]
    have hrem_toNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_u64]
    have hsub_len :
        BitVec.ofNat 64 bufBytes.length - BitVec.ofNat 64 acc.length =
          BitVec.ofNat 64 rem.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hacc_toNat, hlen_toNat]; omega),
        hlen_toNat, hacc_toNat, hrem_toNat]
      omega
    have hsplit_pts :
        ptsTo bufPtr .full bufBytes =
          (ptsTo bufPtr .full acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full rem) := by
      rw [← hsplit]
      exact ptsTo_append (by omega)
    let nw : Nat := min rem.length MAX_RW_COUNT
    have hnw_pos : 0 < nw := by dsimp only [nw]; omega
    have hnw_le : nw ≤ rem.length := Nat.min_le_left _ _
    have hnw_u64 : nw < 2 ^ 64 := by omega
    have hnw_toNat : (BitVec.ofNat 64 nw).toNat = nw := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw_u64]
    have hnw_add1_ne : (BitVec.ofNat 64 nw + 1#64 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have hv := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, hnw_toNat] at hv
      have hlt64 : nw + 1 < 2 ^ 64 := by
        have : (0xfffffffffffff001 : Nat) + 1 < 2 ^ 64 := by decide
        omega
      change (nw + 1) % 2 ^ 64 = 0 at hv
      rw [Nat.mod_eq_of_lt hlt64] at hv
      omega
    have hnw_ne0 : (BitVec.ofNat 64 nw == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have hv := congrArg BitVec.toNat heq
      rw [hnw_toNat] at hv
      change nw = 0 at hv
      omega
    have hsum_u64 : acc.length + nw < 2 ^ 64 := by omega
    have hsum_toNat : (BitVec.ofNat 64 (acc.length + nw)).toNat = acc.length + nw := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_u64]
    have hadd_acc :
        BitVec.ofNat 64 nw + BitVec.ofNat 64 acc.length =
          BitVec.ofNat 64 (acc.length + nw) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hnw_toNat, hacc_toNat, hsum_toNat]
      have hcomm : nw + acc.length = acc.length + nw := Nat.add_comm _ _
      rw [hcomm, Nat.mod_eq_of_lt hsum_u64]
    dsimp only [nw] at hnw_add1_ne hnw_ne0 hadd_acc
    -- Block 3: set panicked=1, call write(1, bufPtr + acc.len, rem.len), check ret != -1
    wp_erased_enter
    wp_erased_pure
    dsimp only [ptsToU8]
    refine Entails.trans (by sep_perm)
      (wpOps_cons_store_full_erased_val (addr := bwPtr + 24#64) (oldBs := [0#8]) (newBs := [1#8])
        rfl rfl rfl ?_)
    wp_erased_pure
    have hPreSplit :
        ((ptsToU64 bwPtr .full cap ∗ ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
            ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
            ptsTo bufPtr .full bufBytes ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) ∗
            stdoutStream (outBytes ++ acc)) ∗ ptsTo (bwPtr + 24#64) .full [1#8]) ⊢
        ((writeSpec acc rem hsplit hrem_pos hguard).pre
            [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
             .int .w64 (BitVec.ofNat 64 rem.length)] ∗
          (ptsToU64 bwPtr .full cap ∗ ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
            ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
            ptsTo (bwPtr + 24#64) .full [1#8] ∗
            ptsTo bufPtr .full acc ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length))) := by
      rw [hsplit_pts]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (hWritePre acc rem hsplit hrem_pos hguard))
    refine wpOps_cons_call_erased_frame
      (args := [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
                .int .w64 (BitVec.ofNat 64 rem.length)])
      ?_ (hCallWrite acc rem hsplit hrem_pos hguard) hPreSplit ?_
    · dsimp only [envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [hsub_len]
    intro writeRets
    refine Entails.trans (sepConj_mono_right _ (hWritePost acc rem hsplit hrem_pos hguard writeRets)) ?_
    refine frame_pure_elim fun hWriteRet => ?_
    subst hWriteRet
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
    dsimp only [Val.asBool, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [hnw_add1_ne, Bool.false_eq_true, ↓reduceIte]
    -- Block 4: clear panicked := 0, br 6
    wp_erased_enter
    wp_erased_pure
    refine Entails.trans (by sep_perm)
      (wpOps_cons_store_full_erased_val (addr := bwPtr + 24#64) (oldBs := [1#8]) (newBs := [0#8])
        rfl rfl rfl ?_)
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    -- Block 6: check nw == 0 (false) → Block 7
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
    dsimp only [Val.asBool, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [hnw_ne0, Bool.false_eq_true, ↓reduceIte]
    -- Block 7: written' := nw + acc.length → Block 2
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [hadd_acc]
    -- Block 2: loop condition `len ≤u written'`
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    by_cases hdone : bufBytes.length ≤ acc.length + nw
    · -- Exit loop: `nw = rem.length`, `acc.length + nw = bufBytes.length`
      have hnw_eq : nw = rem.length := by omega
      have hsum_eq : acc.length + min rem.length MAX_RW_COUNT = bufBytes.length := by
        dsimp only [nw] at hdone; omega
      have hUleSelf :
          (BitVec.ofNat 64 bufBytes.length).ule (BitVec.ofNat 64 bufBytes.length) = true := by
        rw [BitVec.ule_eq_decide]
        exact decide_eq_true (Nat.le_refl _)
      refine wpTerm_condBr_true_erased (A := arm64V4Arch) ?_ ?_
      · dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [hsum_eq, hUleSelf]
      dsimp only [envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [hsum_eq, BitVec.sub_self]
      -- Block 9: true → Block 10
      wp_erased_enter
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_true_erased (A := arm64V4Arch) hUleSelf ?_
      dsimp only [envGetList, envGet, List.map, List.reverse, List.reverseAux,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      -- Block 10: load `bufPtr`, call `memmove(bufPtr, bufPtr + len, 0)` → Block 12
      wp_erased_enter
      wp_erased_pure
      dsimp only [ptsToU64]
      refine Entails.trans (by sep_perm)
        (wpOps_cons_load_erased_val (addr := bwPtr + 8#64) (dq := .full) (bs := leBytes64 bufPtr)
          rfl (by simp [leBytes64]) ?_)
      rw [decode_leBytes64]
      wp_erased_pure
      refine wpOps_cons_call_erased_frame
        (args := [.int .w64 bufPtr, .int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length), .int .w64 0#64])
        (Frame := _)
        ?_ hCallMemmove
        (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ hMemmovePre)) ?_
      · dsimp only [envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        simp only [BitVec.zero_or]
      intro mmRets
      refine Entails.trans (sepConj_mono_right _ (hMemmovePost mmRets)) ?_
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hMmRet => ?_)
      subst hMmRet
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      -- Block 12: store `len := 0` → Block 13
      wp_erased_enter
      wp_erased_pure
      refine Entails.trans (by sep_perm)
        (wpOps_cons_store_full_erased_val (addr := bwPtr + 16#64)
          (oldBs := leBytes64 (BitVec.ofNat 64 bufBytes.length)) (newBs := leBytes64 0#64)
          rfl (by simp [leBytes64]) rfl ?_)
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      -- Block 13: reclaim buffer and return `[0#64]`
      have hout_eq : (outBytes ++ acc) ++ rem.take nw = outBytes ++ bufBytes := by
        rw [hnw_eq, List.take_length, List.append_assoc, hsplit]
      refine flush_buf_blk13_wp onExit envCtx cfg ab _ _ ?_
      have hBufReunite :
          (ptsTo bufPtr .full acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full rem ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length)) ⊢
          |==> ptsToUninit bufPtr cap.toNat := by
        rw [← sepConj_assoc, ← hsplit_pts]
        exact flush_buf_to_uninit hlen_le_cap
      have hStep := sepConj_mono_left
        (ptsTo bwPtr .full (leBytes64 cap) ∗ ptsTo (bwPtr + 8#64) .full (leBytes64 bufPtr) ∗
          ptsTo (bwPtr + 16#64) .full (leBytes64 0#64) ∗ ptsTo (bwPtr + 24#64) .full [0#8] ∗
          stdoutStream (outBytes ++ bufBytes))
        hBufReunite
      rw [hout_eq]
      exact Entails.trans (by sep_perm) (Entails.trans hStep (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    · -- Continue loop: `acc.length + nw < bufBytes.length`, so `MAX_RW_COUNT < rem.length ≤ bufBytes.length`
      have hUleFalse : (BitVec.ofNat 64 bufBytes.length).ule (BitVec.ofNat 64 (acc.length + nw)) = false := by
        rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, hlen_toNat, hsum_toNat]
        exact hdone
      refine wpTerm_condBr_false_erased (A := arm64V4Arch) ?_ ?_
      · dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
        exact hUleFalse
      dsimp only [envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      let acc' := acc ++ rem.take nw
      let rem' := rem.drop nw
      have hacc'_len : acc'.length = acc.length + nw := by
        change (acc ++ rem.take nw).length = _
        rw [List.length_append, List.length_take]
        omega
      have hrem'_len : rem'.length = rem.length - nw := List.length_drop
      have hsplit' : acc' ++ rem' = bufBytes := by
        change (acc ++ rem.take nw) ++ rem.drop nw = bufBytes
        rw [List.append_assoc, List.take_append_drop, hsplit]
      have hgtMax : MAX_RW_COUNT < bufBytes.length := by
        dsimp only [nw] at hdone
        omega
      rw [← hacc'_len]
      have hIh := ih acc' rem' hsplit' (by rw [hrem'_len]; omega) (by rw [hrem'_len]; omega)
        (Or.inr hgtMax)
      refine Entails.trans ?_ hIh
      dsimp only [ptsToU8]
      rw [hsplit_pts, show (outBytes ++ acc) ++ rem.take nw = outBytes ++ acc' from List.append_assoc _ _ _]
      sep_perm

/-- Reusable V4 WP proof for `BufWriter<StdoutRaw>::flush_buf` (`buf_writer_flush_buf_l2`).
    Serves both `buf_writer_flush_buf_gen_atom_ok` (arbitrary `cap < syscallErrThreshold`) and
    `buf_writer_flush_buf_atom_ok` (single-write `cap ≤ MAX_RW_COUNT`). -/
theorem buf_writer_flush_buf_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hlen_le_cap : bufBytes.length ≤ cap.toNat)
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (writeSpec : ∀ (acc rem : List (BitVec 8)), acc ++ rem = bufBytes → 0 < rem.length →
      (acc = [] ∨ MAX_RW_COUNT < bufBytes.length) → V4CallSpec SepProp)
    (hCallWrite : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bufBytes) (hpos : 0 < rem.length)
        (hg : acc = [] ∨ MAX_RW_COUNT < bufBytes.length),
      envCtx.calls 0 (ccId_gpr 3 1) (writeSpec acc rem hsp hpos hg))
    (hWritePre : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bufBytes) (hpos : 0 < rem.length)
        (hg : acc = [] ∨ MAX_RW_COUNT < bufBytes.length),
      (ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full rem ∗ stdoutStream (outBytes ++ acc)) ⊢
        (writeSpec acc rem hsp hpos hg).pre
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)])
    (hWritePost : ∀ (acc rem : List (BitVec 8)) (hsp : acc ++ rem = bufBytes) (hpos : 0 < rem.length)
        (hg : acc = [] ∨ MAX_RW_COUNT < bufBytes.length) (rets : List Val),
      (writeSpec acc rem hsp hpos hg).post
          [.int .w64 1#64, .int .w64 (bufPtr + BitVec.ofNat 64 acc.length),
            .int .w64 (BitVec.ofNat 64 rem.length)] rets ⊢
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT))]⌝ ∗
        ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full rem ∗
        stdoutStream ((outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT)))
    (memmoveSpec : V4CallSpec SepProp)
    (hCallMemmove : envCtx.calls 1 (ccId_gpr 3 1) memmoveSpec)
    (hMemmovePre : (emp : SepProp) ⊢
      memmoveSpec.pre [.int .w64 bufPtr, .int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length), .int .w64 0#64])
    (hMemmovePost : ∀ rets,
      memmoveSpec.post [.int .w64 bufPtr, .int .w64 (bufPtr + BitVec.ofNat 64 bufBytes.length), .int .w64 0#64] rets ⊢
      ⌜rets = [.int .w64 bufPtr]⌝) :
    (ptsToU64 bwPtr .full cap ∗
     ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
     ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
     ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
     ptsTo bufPtr .full bufBytes ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length) ∗
     stdoutStream outBytes ∗
     allocaRes buf_writer_flush_buf_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg buf_writer_flush_buf_l2 ab
        (fun rets => |==> (allocaRes buf_writer_flush_buf_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 bwPtr .full cap ∗
          ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
          ptsToU64 (bwPtr + 16#64) .full 0#64 ∗
          ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
          ptsToUninit bufPtr cap.toNat ∗
          stdoutStream (outBytes ++ bufBytes)))
        (fun rets => |==> (allocaRes buf_writer_flush_buf_l2.allocas ab ∗ ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 bwPtr .full cap ∗
          ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
          ptsToU64 (bwPtr + 16#64) .full 0#64 ∗
          ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
          ptsToUninit bufPtr cap.toNat ∗
          stdoutStream (outBytes ++ bufBytes)))
        (fun out _ => onExit out) [.int .w64 bwPtr] := by
  have hlen_u64 : bufBytes.length < 2 ^ 64 := by
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  dsimp only [wpFnTerm]
  have hAllocEmp : allocaRes buf_writer_flush_buf_l2.allocas ab = emp := rfl
  simp only [hAllocEmp, sepConj_emp, emp_sepConj]
  wp_erased_enter
  wp_erased_pure
  dsimp only [ptsToU64]
  refine Entails.trans (by sep_perm)
    (wpOps_cons_load_erased_val (addr := bwPtr + 16#64) (dq := .full)
      (bs := leBytes64 (BitVec.ofNat 64 bufBytes.length))
      rfl (by simp [leBytes64]) ?_)
  rw [decode_leBytes64]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
  dsimp only [Val.asBool, envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  cases hlen : bufBytes with
  | nil =>
    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte,
      BitVec.add_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj, List.append_nil]
    -- Block 8 → Block 13
    wp_erased_enter
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine flush_buf_blk13_wp onExit envCtx cfg ab _ _ ?_
    exact Entails.trans (by sep_perm) (bupd_intro _)
  | cons b bs =>
    subst hlen
    have hpos : 0 < (b :: bs).length := Nat.succ_pos _
    have hne0 : (BitVec.ofNat 64 (b :: bs).length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have hv := congrArg BitVec.toNat heq
      rw [hlen_toNat] at hv
      change (b :: bs).length = 0 at hv
      omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    -- Block 1: load `bufPtr`, jump to Block 3
    wp_erased_enter
    wp_erased_pure
    refine Entails.trans (by sep_perm)
      (wpOps_cons_load_erased_val (addr := bwPtr + 8#64) (dq := .full) (bs := leBytes64 bufPtr)
        rfl (by simp [leBytes64]) ?_)
    rw [decode_leBytes64]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [BitVec.zero_or]
    have hLoop := flush_buf_loop_v4_wp onExit envCtx cfg ab bwPtr cap bufPtr (b :: bs) outBytes
      hlen_le_cap hcap_err writeSpec hCallWrite hWritePre hWritePost memmoveSpec hCallMemmove
      hMemmovePre hMemmovePost (b :: bs).length [] (b :: bs) rfl hpos (Nat.le_refl _) (Or.inl rfl)
    refine Entails.trans ?_ hLoop
    dsimp only [ptsToU64]
    rw [List.append_nil]
    sep_perm

end VerifiedLibraries.RustStd.Io.UnixStdoutV4Wp
