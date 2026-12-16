/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.RustMainV4Env
public import CaseStudies.Hashbrown.Proofs.V4.RustMainPrescanV4
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus

/-!
# V4 `Shallow` Command Scanner, 9 Command Arms, & Single-Line Dispatch for `hashbrown_cli::main`

Verifies against `CaseStudies.Hashbrown.Generated.V4.CliRustMainV4.cliRustMain_l2`:
1. Command byte scanner (`Blocks 23..27` → `Block 28`, `Blocks 22..27` → `Block 28`) via
   `RegionLiftTerm` + `regionLiftTerm_loop` + `wpOps_load_bufByte` (`wpOps_load_world`) over
   `WorldState SepProp` (`w.mem = stdinBufMem origPtr origStdin`, zero `ptsTo_split`).
2. Shared `print_u64` tail (`Block 45`) and all 9 command arms (`insert`, `remove`, `get`,
   `contains`, `with_capacity`, `len`, `is_empty`, `clear`, invalid) via `rm_l2_steps`,
   `wp_erased_split`, `wpOps_store_bupd_erased`, and `wpOps_call_abi{0,1,2}`.
3. Single-line `parse_command` & 9-way tag dispatch (`Blocks 28..49` → `Block 21`) via
   `RegionLiftTerm` + `wpOps_call_parseCommand_world` (`parseCommandSummary`, framing `w.mem`
   untouched by `rfl`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow CaseStudies.Hashbrown.Generated.V4.CliRustMainV4

public section

/-! ## 1. Shallow `RegionLiftTerm` Command Scanner (`Blocks 22..27` → `Block 28`) -/

/-- Inner command byte scan (`Blocks 23..27` → `Block 28`) lifted via `RegionLiftTerm` +
    `regionLiftTerm_loop` over `WorldState SepProp` (`stdinBufMem` + `wpOps_load_bufByte`). -/
theorem rust_main_cmd_byte_region {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (w0 : WorldState SepProp) (origPtr : BitVec 64) (origStdin : List (BitVec 8))
    (bodyLen pos : Nat)
    (hMem : w0.mem = stdinBufMem origPtr origStdin)
    (hBnd : origPtr.toNat + origStdin.length ≤ 2 ^ 64)
    (hBody : bodyLen ≤ origStdin.length)
    (hLt64 : origStdin.length < 2 ^ 64) :
    let rem := (origStdin.take bodyLen).drop pos
    RegionLiftTerm arm64V4Arch .erased envCtx cfg cliRustMain_l2 ab post tailPost
      (fun out _ => onExit out) sepPropState
      { entry := 23, bodyBlocks := [23, 24, 25, 26, 27], exits := [28] }
      (fun args w =>
        w = w0 ∧ ∃ idx : Nat, ∃ hidx : idx < rem.length,
          args = blk23ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos)
            (BitVec.ofNat 64 rem.length) (BitVec.ofNat 64 idx) ∧
          ∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8)
      (fun exitBlk exitArgs w' =>
        exitBlk = 28 ∧ w' = w0 ∧
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            exitArgs = blk28ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 64 k)
              (origPtr + BitVec.ofNat 64 (pos + k + 1)) 0#64
              (BitVec.ofNat 64 (rem.drop (k + 1)).length)) ∨
          (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            ∃ nextPtr nextLen,
              exitArgs = blk28ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos)
                (BitVec.ofNat 64 rem.length) nextPtr 1#64 nextLen))) := by
  intro rem
  have hRemLen : rem.length = bodyLen - pos := take_drop_length_eq hBody
  have hRemLt64 : rem.length < 2 ^ 64 := by omega
  refine regionLiftTerm_loop _
    (fun args _ => rem.length - (args.getD 1 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨hW, idx, hidx, hArgs, hno⟩, hMeas⟩ hExit
  subst w; subst hArgs
  dsimp only [blk23ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as64] at hMeas
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at hMeas
  have hOff : pos + idx < origStdin.length := by omega
  have hByteEq : origStdin[pos + idx]'hOff = rem[idx]'hidx :=
    (take_drop_getElem_eq hBody hidx).symm
  dsimp only [blk23ArgsV4]
  rm_l2_steps
  rcases w0 with ⟨mem0, u0⟩
  dsimp only at hMem; subst hMem
  refine wpOps_load_bufByte (base := origPtr) (bs := origStdin) (u := u0) (off := pos + idx)
    hBnd hOff (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
  rw [hByteEq]
  wp_erased_steps
  wp_erased_split hbr
  · -- Found `0x0a` at `idx` → Block 27 → exit Block 28
    have hnl : rem[idx]'hidx = 0x0a#8 := by
      have h32 : (rem[idx]'hidx).zeroExtend 32 = 10#32 := by
        have := beq_iff_eq.mp hbr; bv_omega
      exact (zext32_eq_0a_iff _).mp h32
    rm_l2_steps
    have hsplit := splitOnByte_of_first_sep hidx hnl hno
    have hrem_len :
        ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 rem.length =
          BitVec.ofNat 64 (rem.drop (idx + 1)).length := by
      have hdl : (rem.drop (idx + 1)).length = rem.length - (idx + 1) := List.length_drop
      rw [hdl]; exact not_add_ofNat_eq_sub hidx hRemLt64
    have hptr1 : origPtr + BitVec.ofNat 64 pos + BitVec.ofNat 64 idx + 1#64 =
        origPtr + BitVec.ofNat 64 (pos + idx + 1) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; rfl
    have hz0 : BitVec.zeroExtend W.w64.bits (0#32 ||| 0#32) = 0#64 := rfl
    rw [hrem_len, hptr1, hz0]
    exact hExit 28 _ ⟨stdinBufMem origPtr origStdin, u0⟩ (by simp)
      (Or.inr ⟨by simp, rfl, rfl, Or.inl ⟨idx, hidx, hsplit, rfl⟩⟩)
  · -- Not `0x0a` at `idx` → Block 24
    have hne : rem[idx]'hidx ≠ 0x0a#8 := fun heq => by rw [heq] at hbr; simp at hbr
    have hno' : ∀ j (hj : j < idx + 1), rem[j]'(by omega) ≠ 0x0a#8 := fun j hj =>
      if hje : j = idx then hje ▸ hne else hno j (by omega)
    have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      rw [← BitVec.ofNat_add]
    rm_l2_steps
    wp_erased_split hne_end
    · -- `idx + 1 ≠ rem.length` → back-edge to Block 23
      have hlt_next : idx + 1 < rem.length :=
        Classical.byContradiction fun hge => by
          have heq : idx + 1 = rem.length := by omega
          rw [hidx1, heq] at hne_end; simp at hne_end
      rw [hidx1]
      refine hExit 23 _ ⟨stdinBufMem origPtr origStdin, u0⟩ (by simp)
        (Or.inl ⟨rfl, ⟨rfl, idx + 1, hlt_next, rfl, hno'⟩, ?_⟩)
      dsimp only [blk23ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]; omega
    · -- `idx + 1 = rem.length` → Block 25 → exit Block 28 (`done = 1`)
      have heq_len : idx + 1 = rem.length := by
        rw [hidx1] at hne_end
        have heq : BitVec.ofNat 64 rem.length = BitVec.ofNat 64 (idx + 1) := bne_eq_false_iff_eq.mp hne_end
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega
      have hsplit : Pure.splitOnByte 0x0a#8 rem = [rem] :=
        splitOnByte_of_no_sep fun j hj => hno' j (by omega)
      rm_l2_steps
      have h1_eq : BitVec.zeroExtend W.w64.bits 1#32 = 1#64 := rfl
      rw [h1_eq, BitVec.zero_or, BitVec.zero_or]
      exact hExit 28 _ ⟨stdinBufMem origPtr origStdin, u0⟩ (by simp)
        (Or.inr ⟨by simp, rfl, rfl, Or.inr ⟨hsplit, _, _, rfl⟩⟩)

/-- Command scanner entry (`Blocks 22..27` → `Block 28`) as a `RegionLiftTerm` over `WorldState SepProp`. -/
theorem rust_main_cmd_scan_region {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (w0 : WorldState SepProp) (origPtr : BitVec 64) (origStdin : List (BitVec 8))
    (bodyLen pos : Nat)
    (hMem : w0.mem = stdinBufMem origPtr origStdin)
    (hBnd : origPtr.toNat + origStdin.length ≤ 2 ^ 64)
    (hBody : bodyLen ≤ origStdin.length)
    (hLt64 : origStdin.length < 2 ^ 64) :
    let rem := (origStdin.take bodyLen).drop pos
    RegionLiftTerm arm64V4Arch .erased envCtx cfg cliRustMain_l2 ab post tailPost
      (fun out _ => onExit out) sepPropState
      { entry := 22, bodyBlocks := [22, 23, 24, 25, 26, 27], exits := [28] }
      (fun args w =>
        w = w0 ∧ args = blk22ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 64 rem.length))
      (fun exitBlk exitArgs w' =>
        exitBlk = 28 ∧ w' = w0 ∧
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            exitArgs = blk28ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 64 k)
              (origPtr + BitVec.ofNat 64 (pos + k + 1)) 0#64
              (BitVec.ofNat 64 (rem.drop (k + 1)).length)) ∨
          (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            ∃ nextPtr nextLen,
              exitArgs = blk28ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos)
                (BitVec.ofNat 64 rem.length) nextPtr 1#64 nextLen))) := by
  intro rem
  have hRemLen : rem.length = bodyLen - pos := take_drop_length_eq hBody
  have hRemLt64 : rem.length < 2 ^ 64 := by omega
  intro args w F ⟨hW, hArgs⟩ hExit
  subst w; subst hArgs
  dsimp only [blk22ArgsV4]
  rm_l2_steps
  wp_erased_split hempty
  · have hlen0 : rem.length = 0 := by
      have heq : BitVec.ofNat 64 rem.length = 0#64 := beq_iff_eq.mp hempty
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt64] at ht; exact ht
    have hrem_nil : rem = [] := List.eq_nil_of_length_eq_zero hlen0
    rm_l2_steps
    have h1_eq : BitVec.zeroExtend W.w64.bits 1#32 = 1#64 := rfl
    have hz0 : BitVec.ofNat 64 rem.length = 0#64 := by rw [hlen0]
    rw [h1_eq, BitVec.zero_or, ← hz0]
    exact hExit 28 _ w0 (by simp) ⟨rfl, rfl, Or.inr ⟨by rw [hrem_nil]; rfl, _, _, rfl⟩⟩
  · have hpos : 0 < rem.length :=
      Classical.byContradiction fun hle0 => by
        have hz : rem.length = 0 := by omega
        rw [hz] at hempty; simp at hempty
    have hByte := rust_main_cmd_byte_region (onExit := onExit) (pl := pl) (envCtx := envCtx)
      (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
      w0 origPtr origStdin bodyLen pos hMem hBnd hBody hLt64
    dsimp only at hByte
    exact hByte _ w0 F ⟨rfl, 0, hpos, rfl, fun _ hj => by omega⟩ hExit

/-! ## 2. Shared `print_u64` Tail (`Block 45`) & 9 Command Arms -/

section CmdArms

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
  {rs : RustStdIface onExit pl m}
  {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse : Dfrac} {lseFlag : BitVec 8}
  {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}

/-- Shared `print_u64` tail (`Block 45` → `Block 21`) used by `get` (`Some v`) and `len`. -/
theorem rust_main_print_u64_wp_v4 [SepPersistent ctx]
    {net live cnt : Nat} {sc : Bool} {outPre : List (BitVec 8)}
    {v nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hk : (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outPre ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
        ta.Pool net live cnt false ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outPre ∗ ta.Pool net live cnt sc ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 45
        (blkWithX0ArgsV4 pl ab v nextPtr done nextLen) := by
  dsimp only [blkWithX0ArgsV4]
  rm_l2_enter
  have hp_ok : AbiCallOk onExit (pl.atomAddr printU64Atom.id) ctx
      (printU64CliSpec pl m ta rs v tp tid dqCap dqTp dqTid dqLse lseFlag net live cnt sc outPre) := by
    rw [← hpl_cli.sym_print_u64]
    exact print_u64_sym_ok m ta rs v tp tid dqCap dqTp dqTid dqLse lseFlag
      net live cnt sc outPre hpl_cli hctx_cli hrs
  refine wpOps_call_abi0 (cc := aapcs64CallConv 1 0 0 0 false) (ctx := ctx) (sym := 16) (ccId := 3)
    (stackNeed := 48 + stdioPrintCliStackNeed rs)
    (sig := CallSig.c 1 0 (48 + stdioPrintCliStackNeed rs) .sysv)
    (hRetLocs := rfl)
    (hSig := callConvToCallSig?_aapcs64C 1 0 (48 + stdioPrintCliStackNeed rs) .sysv)
    (hOk := hp_ok) (hStack := Nat.le_refl _)
    (preP := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outPre ∗ ta.Pool net live cnt sc)
    (Q := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m false (outPre ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
      ta.Pool net live cnt false)
    (F := R) ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    have hid : printU64Atom.id = rNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64AtomId := by decide
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero, hid] using h
  · sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    have hx0 : rb.x0 = v := readArgs_c1 (Or.inl hArgs)
    dsimp only [printU64CliSpec]
    exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hstdout_invs⟩ (Entails.refl _)) (bupd_intro _)
  · wp_erased_steps
    exact Entails.trans (by sep_perm) hk

/-- Shared `print_bool(b)` call step used by `contains` (`Block 43`) and `is_empty` (`Block 32`). -/
private theorem rust_main_print_bool_call [SepPersistent ctx]
    {net live cnt : Nat} {sc : Bool} {outPre : List (BitVec 8)} {b : Bool}
    {env : List Val} {rest : List Op} {k : List Val → SepProp} {P F : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : StdoutFmtWriteDeps onExit pl ctx outPre)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hArg : envGetList env [0] = [.int .w64 (if b then 1#64 else 0#64)])
    (hSplit : P ⊢ (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m sc outPre ∗ ta.Pool net live cnt sc) ∗ F)
    (hCont : ((StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outPre ++ Pure.formatBoolOut b) ∗ ta.Pool net live cnt false) ∗ F) ⊢
      wpOps arm64V4Arch .erased (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg ab
        (fun out _ => onExit out) rest env k) :
    P ⊢ wpOps arm64V4Arch .erased (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg ab
      (fun out _ => onExit out) (.call 11 3 [0] :: rest) env k := by
  have hb_ok : AbiCallOk onExit (pl.atomAddr printBoolAtom.id) ctx
      (printBoolCliSpec pl m ta rs b tp tid dqCap dqTp dqTid dqLse lseFlag net live cnt sc outPre) := by
    rw [← hpl_cli.sym_print_bool]
    exact print_bool_sym_ok m ta rs b tp tid dqCap dqTp dqTid dqLse lseFlag
      net live cnt sc outPre hpl_cli hctx_cli hrs hfwd
  refine wpOps_call_abi0 (cc := aapcs64CallConv 1 0 0 0 false) (ctx := ctx) (sym := 11) (ccId := 3)
    (stackNeed := 48 + stdioPrintCliStackNeed rs)
    (sig := CallSig.c 1 0 (48 + stdioPrintCliStackNeed rs) .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 1 0 (48 + stdioPrintCliStackNeed rs) .sysv)
    (hOk := hb_ok) (hStack := Nat.le_add_left _ _)
    (preP := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outPre ∗ ta.Pool net live cnt sc)
    (Q := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m false (outPre ++ Pure.formatBoolOut b) ∗ ta.Pool net live cnt false)
    (F := F) ?_ hSplit ?_ (fun _ _ => Entails.refl _) hCont
  · intro _ h
    have hid : printBoolAtom.id = rNvCsgSBH4q8JdHO_13hashbrown_cli10print_boolAtomId := by decide
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero, hid] using h
  · intro rb hArgs
    rw [hArg] at hArgs
    have hx0 : rb.x0 = (if b then 1#64 else 0#64) := readArgs_c1 (Or.inl hArgs)
    dsimp only [printBoolCliSpec]
    exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hstdout_invs⟩ (Entails.refl _)) (bupd_intro _)

/-- `insert k v` arm (`Block 46` → `Block 21`). -/
theorem rust_main_cmd_insert_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k v nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hcmd : Pure.parseCliCommand line = some (.insert k v))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : ∀ entries', CliLoopPureInv L (consumed + (line.length + 1)) entries' (cliMapInsert k v mapM) outAcc sc →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries' (cliMapInsert k v mapM) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries') (liveTableCount entries') sc ∗
        ptsToU64 (rmBase ab + 72#64) .full k ∗ ptsToU64 (rmBase ab + 80#64) .full v ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (rmBase ab + 72#64) .full k ∗ ptsToU64 (rmBase ab + 80#64) .full v ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 46 (blk21ArgsV4 pl ab nextPtr done nextLen) := by
  have hdup : U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ⊢
      ⌜∃ gl items : Nat, Pure.SwissTableInv entries gl items ∧ Pure.RefinesAssocMap entries mapM⌝ ∗
        U64MapOwn m.Block (rmBase ab + 24#64) entries mapM := by
    rw [← pers_and_eq_sepConj]
    exact sepAnd_intro u64MapOwn_invs_entails (Entails.refl _)
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  refine Entails.trans (Q := ⌜∃ gl items : Nat, Pure.SwissTableInv entries gl items ∧
    Pure.RefinesAssocMap entries mapM⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨gl, items, hst, href⟩ => ?_
  have hb_ok := insertBudgetOk_of_loopInv k hinv hcons hmax hst href
  dsimp only [blk21ArgsV4]
  rm_l2_enter
  wp_erased_pure
  rw [ab0_128_neg30]
  wp_erased_steps
  rw [ab0_add_32]
  have hins_ok := ops.insert_ok (rmBase ab + 24#64) k v entries mapM
    (Pure.hashbrownNetBudget L) (liveTableCost entries) sc
  refine wpOps_call_abi2 (cc := aapcs64CallConv 3 2 0 0 false) (ctx := ctx) (sym := 17) (ccId := 10)
    (stackNeed := 256 + Nat.max m.mallocStackNeed m.freeStackNeed)
    (sig := CallSig.c 3 2 (256 + Nat.max m.mallocStackNeed m.freeStackNeed) .sysv)
    (hRetLocs := rfl)
    (hSig := callConvToCallSig?_aapcs64C 3 2 (256 + Nat.max m.mallocStackNeed m.freeStackNeed) .sysv)
    (hOk := hins_ok) (hStack := Nat.le_refl _)
    (preP := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
    (Q := fun _ _ => ∃ₛ entries' : List Pure.BucketEntry,
      ⌜entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted ∧
        liveTableCost entries' ≤ Pure.hashbrownNetBudget L⌝ ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries' (cliMapInsert k v mapM) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries') (liveTableCount entries') sc)
    (F := ptsToU64 (rmBase ab + 72#64) .full k ∗ ptsToU64 (rmBase ab + 80#64) .full v ∗ R)
    ?_ ?_ ?_ ?_ ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · unfold ptsToU64; sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    rcases readArgs_c3 (Or.inr (Or.inr hArgs)) with ⟨hx0, hx1, hx2⟩
    dsimp only [hbInsertSpec]
    exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hb_ok⟩ (Entails.refl _)) (bupd_intro _)
  · intro _ _
    dsimp only [hbInsertSpec]
    refine sepExists_elim fun entries' => pure_sepConj_elim_left fun ⟨hdel', hlive', _⟩ => ?_
    rw [Nat.sub_self, Nat.zero_add] at hlive' ⊢
    refine Entails.trans ?_ (sepExists_intro _ entries')
    exact pure_sepConj_intro_left ⟨hdel', hlive'⟩ (Entails.refl _)
  · intro _ _
    rw [sepExists_sepConj_left]; refine sepExists_elim fun entries' => ?_
    refine Entails.trans (Q := ⌜entries'.countP Pure.BucketEntry.isDeleted ≤
      entries.countP Pure.BucketEntry.isDeleted ∧
      liveTableCost entries' ≤ Pure.hashbrownNetBudget L⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hdel', hlive'⟩ => ?_
    wp_erased_steps
    refine Entails.trans (by sep_perm) (hk entries'
      ⟨by rw [← pure_assocInsert_eq]; exact Pure.nodup_keys_assocInsert hinv.nodup, hlive',
       by rw [← pure_assocInsert_eq]; exact Pure.weightInv_step_insert hinv.weight hcmd hdel',
       hinv.sc_eq⟩)

/-- `remove k` arm (`Block 20` → `Block 21`). -/
theorem rust_main_cmd_remove_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hcmd : Pure.parseCliCommand line = some (.remove k))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', entries'.length = entries.length →
      CliLoopPureInv L (consumed + (line.length + 1)) entries' (cliMapErase k mapM) outAcc sc →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries' (cliMapErase k mapM) ∗
        ptsToU64 (rmBase ab + 72#64) .full k ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      ptsToU64 (rmBase ab + 72#64) .full k ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 20 (blk21ArgsV4 pl ab nextPtr done nextLen) := by
  dsimp only [blk21ArgsV4]
  rm_l2_enter
  wp_erased_pure
  rw [ab0_128_neg30]
  wp_erased_steps
  rw [ab0_add_32]
  have hrem_ok := ops.remove_ok (rmBase ab + 24#64) k entries mapM
  refine wpOps_call_abi2 (cc := aapcs64CallConv 2 2 0 0 false) (ctx := ctx) (sym := 8) (ccId := 2)
    (stackNeed := 0) (sig := CallSig.c 2 2 0 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 2 2 0 .sysv)
    (hOk := hrem_ok) (hStack := Nat.le_refl _)
    (preP := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (Q := fun _ _ => ∃ₛ entries' : List Pure.BucketEntry,
      ⌜entries'.length = entries.length ∧
        entries'.countP Pure.BucketEntry.isDeleted ≤
          entries.countP Pure.BucketEntry.isDeleted + (if (cliMapLookup k mapM).isSome then 1 else 0)⌝ ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries' (cliMapErase k mapM))
    (F := ptsToU64 (rmBase ab + 72#64) .full k ∗ R) ?_ ?_ ?_ ?_ ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · unfold ptsToU64; sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    rcases readArgs_c2 (Or.inr (Or.inr hArgs)) with ⟨hx0, hx1⟩
    dsimp only [hbRemoveSpec]
    exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)) (bupd_intro _)
  · intro _ _
    dsimp only [hbRemoveSpec]
    refine sepExists_elim fun entries' => pure_sepConj_elim_left fun ⟨hlen', hdel', _⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ entries')
    exact pure_sepConj_intro_left ⟨hlen', hdel'⟩ (Entails.refl _)
  · intro _ _
    rw [sepExists_sepConj_left]; refine sepExists_elim fun entries' => ?_
    refine Entails.trans (Q := ⌜entries'.length = entries.length ∧
      entries'.countP Pure.BucketEntry.isDeleted ≤
        entries.countP Pure.BucketEntry.isDeleted + (if (cliMapLookup k mapM).isSome then 1 else 0)⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hlen', hdel'⟩ => ?_
    wp_erased_steps
    refine Entails.trans (by sep_perm) (hk entries' hlen'
      ⟨by rw [← pure_assocErase_eq]; exact Pure.nodup_keys_assocErase hinv.nodup,
       by rw [liveTableCost_of_length_eq hlen']; exact hinv.live,
       by rw [← pure_assocErase_eq]; rw [← pure_assocLookup_eq] at hdel'
          exact Pure.weightInv_step_remove hinv.nodup hinv.weight hcmd hdel',
       hinv.sc_eq⟩)

/-- `get k` arm (`Block 40` → `Block 49` or `Block 41` → `Block 45` → `Block 21`). -/
theorem rust_main_cmd_get_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM)) false →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM))) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗
        ptsToU64 (rmBase ab + 72#64) .full k ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (rmBase ab + 72#64) .full k ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 40 (blk21ArgsV4 pl ab nextPtr done nextLen) := by
  dsimp only [blk21ArgsV4]
  rm_l2_enter
  wp_erased_pure
  rw [ab0_128_neg30]
  wp_erased_steps
  rw [ab0_add_32]
  have hget_ok := ops.get_ok (rmBase ab + 24#64) k entries mapM
  refine wpOps_call_abi2 (cc := aapcs64CallConv 2 2 0 0 false) (ctx := ctx) (sym := 13) (ccId := 2)
    (stackNeed := 0) (sig := CallSig.c 2 2 0 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 2 2 0 .sysv)
    (hOk := hget_ok) (hStack := Nat.le_refl _)
    (preP := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (Q := fun r0 r1 =>
      ⌜match cliMapLookup k mapM with | some v => r0 = 1#64 ∧ r1 = v | none => r0 = 0#64⌝ ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (F := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (rmBase ab + 72#64) .full k ∗ R)
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · unfold ptsToU64; sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    rcases readArgs_c2 (Or.inr (Or.inr hArgs)) with ⟨hx0, hx1⟩
    dsimp only [hbGetSpec]
    exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)) (bupd_intro _)
  · intro r0 r1
    refine Entails.trans (Q := ⌜match cliMapLookup k mapM with
      | some v => r0 = 1#64 ∧ r1 = v | none => r0 = 0#64⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hget => ?_
    wp_erased_steps
    wp_erased_split hbr
    · cases hlk : cliMapLookup k mapM with
      | some v => rw [hlk] at hget; rw [hget.1] at hbr; simp at hbr
      | none =>
        rm_l2_steps
        have hro_none : ctx ⊢ RODataAtomLoaded noneLitAtom pl :=
          Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
        have hnone_ok := stdio_print_none_cli_ok m ta rs tp tid dqCap dqTp dqTid dqLse lseFlag
          (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc
          (outInit ++ outAcc) hro_none hrs (hfwd (outInit ++ outAcc))
        refine wpOps_call_abi0 (cc := aapcs64CallConv 2 0 0 0 false) (ctx := ctx) (sym := 21) (ccId := 12)
          (stackNeed := 48 + stdioPrintCliStackNeed rs)
          (sig := CallSig.c 2 0 (48 + stdioPrintCliStackNeed rs) .sysv)
          (hRetLocs := rfl)
          (hSig := callConvToCallSig?_aapcs64C 2 0 (48 + stdioPrintCliStackNeed rs) .sysv)
          (hOk := hnone_ok) (hStack := Nat.le_add_left _ _)
          (preP := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
            ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
          (Q := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m false ((outInit ++ outAcc) ++ bytesOfString "none\n") ∗
            ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false)
          (F := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
            ptsToU64 (rmBase ab + 72#64) .full k ∗ R)
          ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
        · intro _ h
          simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase, BitVec.add_zero] using h
        · sep_perm
        · intro rb hArgs
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hArgs
          rw [BitVec.zero_or] at hArgs
          rcases readArgs_c2 (Or.inl hArgs) with ⟨hx0, hx1⟩
          dsimp only [stdioPrintLitCliSpec]
          exact Entails.trans (pure_sepConj_intro_left ⟨hx0, by rw [hx1]; decide, hstdout_invs⟩
            (Entails.refl _)) (bupd_intro _)
        · wp_erased_steps
          have hout_eq : outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM) =
              outAcc ++ bytesOfString "none\n" := by rw [pure_assocLookup_eq, hlk]; rfl
          refine Entails.trans ?_ (hk ⟨hinv.nodup, hinv.live,
            Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
            by rw [hout_eq]; exact (isEmpty_append_nonempty none_lit_ne_nil).symm⟩)
          rw [hout_eq, List.append_assoc]; sep_perm
    · cases hlk : cliMapLookup k mapM with
      | none => rw [hlk] at hget; rw [hget] at hbr; simp at hbr
      | some v =>
        rw [hlk] at hget; rcases hget with ⟨_, hr1⟩; subst r1
        rm_l2_steps
        rw [BitVec.zero_or]
        have hout_eq : outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM) =
            outAcc ++ (formatDecimalNat v.toNat ++ bytesOfString "\n") := by
          rw [pure_assocLookup_eq, hlk]; rfl
        refine Entails.trans (by sep_perm) (rust_main_print_u64_wp_v4
          (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
          (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
          (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
          (sc := sc) (outPre := outInit ++ outAcc) (v := v)
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
            ptsToU64 (rmBase ab + 72#64) .full k ∗ R)
          hpl_cli hctx_cli hrs hstdout_invs
          (Entails.trans (by rw [hout_eq, List.append_assoc]; sep_perm)
            (hk ⟨hinv.nodup, hinv.live,
              Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
              by rw [hout_eq]; exact (isEmpty_append_nonempty (formatDecimal_nl_ne_nil v.toNat)).symm⟩)))

/-- `contains k` arm (`Block 43` → `Block 21`). -/
theorem rust_main_cmd_contains_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome) false →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome)) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗
        ptsToU64 (rmBase ab + 72#64) .full k ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (rmBase ab + 72#64) .full k ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 43 (blk21ArgsV4 pl ab nextPtr done nextLen) := by
  dsimp only [blk21ArgsV4]
  rm_l2_enter
  wp_erased_pure
  rw [ab0_128_neg30]
  wp_erased_steps
  rw [ab0_add_32]
  have hcon_ok := ops.contains_key_ok (rmBase ab + 24#64) k entries mapM
  refine wpOps_call_abi1 (cc := aapcs64CallConv 2 1 0 0 false) (ctx := ctx) (sym := 14) (ccId := 9)
    (stackNeed := 0) (sig := CallSig.c 2 1 0 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 2 1 0 .sysv)
    (hOk := hcon_ok) (hStack := Nat.le_refl _)
    (preP := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (Q := fun r0 => ⌜r0 = (if (cliMapLookup k mapM).isSome then 1#64 else 0#64)⌝ ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (F := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (rmBase ab + 72#64) .full k ∗ R)
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · unfold ptsToU64; sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    rcases readArgs_c2 (Or.inr (Or.inl hArgs)) with ⟨hx0, hx1⟩
    dsimp only [hbContainsKeySpec]
    exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)) (bupd_intro _)
  · intro r0
    refine Entails.trans (Q := ⌜r0 = (if (cliMapLookup k mapM).isSome then 1#64 else 0#64)⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
    refine rust_main_print_bool_call
      (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
      (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
      (sc := sc) (F := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
        ptsToU64 (rmBase ab + 72#64) .full k ∗ R)
      hpl_cli hctx_cli hrs (hfwd (outInit ++ outAcc)) hstdout_invs rfl (by sep_perm) ?_
    wp_erased_steps
    refine Entails.trans ?_ (hk ⟨hinv.nodup, hinv.live,
      Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
      (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩)
    rw [pure_assocLookup_eq, List.append_assoc]; sep_perm

/-- `with_capacity cap` arm (`Block 48` → `Block 21`). -/
theorem rust_main_cmd_with_cap_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {cap nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hab_invs : RustMainAllocaInvsV4 ab)
    (hcmd : Pure.parseCliCommand line = some (.withCapacity cap))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', CliLoopPureInv L (consumed + (line.length + 1)) entries' [] outAcc sc →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries' [] ∗
        (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries') (liveTableCount entries') sc ∗
        ptsToU64 (rmBase ab + 72#64) .full cap ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (rmBase ab + 72#64) .full cap ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 48 (blk21ArgsV4 pl ab nextPtr done nextLen) := by
  have hcap_le := parseCliCommand_withCapacity_le hcmd
  have hnew_live :
      liveTableCost (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty) ≤
        Pure.hashbrownNetBudget L := by
    rw [liveTableCost_eq_pure]; exact Pure.withCapacity_cost_le_netBudget hcap_le L
  refine Entails.trans (sepConj_mono_left _ u64MapOwn_open_hdrQ) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun h => ?_
  refine Entails.trans (Q := ⌜Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
    Pure.RefinesAssocMap entries mapM⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hst, href⟩ => ?_
  dsimp only [blk21ArgsV4]
  rm_l2_enter
  wp_erased_pure
  rw [ab0_add_32]
  wp_erased_load
  wp_erased_pure
  wp_erased_load
  wp_erased_pure
  rw [ab0_128_neg30]
  wp_erased_load
  wp_erased_pure
  rw [ab0_128_neg20]
  -- Store `q0` into `rmBase ab + 88` under `|==>`
  refine wpOps_store_bupd_erased (A := arm64V4Arch) (a := rmBase ab + 88#64)
    (F := ptsToUninit ((rmBase ab + 88#64) + 16#64) 16 ∗
      ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
      ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
      TableBackingOwn m.Block h entries ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (rmBase ab + 72#64) .full cap ∗ R)
    (hAddr := rfl)
    (hBupd := by
      refine Entails.trans (Q := (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ _) (by sep_perm) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      rw [ptsToUninit_split (rmBase ab + 88#64) 16 16 (by decide)]
      change _ ⊢ ptsToUninit (rmBase ab + 88#64) 16 ∗ _; unfold ptsToU64; sep_perm) ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE]
  change (ptsTo (rmBase ab + 88#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗ _) ⊢ _
  wp_erased_steps
  -- Call `hashbrown_drop` at `rmBase ab + 88`
  have hdrop_ok := drop_ok_hdrQ ops 88 h entries mapM
    (Pure.hashbrownNetBudget L) (liveTableCost entries) sc
    hab_invs.tmp_ne hab_invs.tmp_al8 hab_invs.tmp_bnd hst href
  have h88_16 : (rmBase ab + 88#64) + 16#64 = rmBase ab + BitVec.ofNat 64 (88 + 16) := by
    rw [BitVec.add_assoc]; rfl
  refine wpOps_call_abi0 (cc := aapcs64CallConv 1 0 0 0 false) (ctx := ctx) (sym := 19) (ccId := 3)
    (stackNeed := 64 + m.freeStackNeed) (sig := CallSig.c 1 0 (64 + m.freeStackNeed) .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 1 0 (64 + m.freeStackNeed) .sysv)
    (hOk := hdrop_ok) (hStack := Nat.le_refl _)
    (preP := ptsTo (rmBase ab + 88#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
      ptsTo ((rmBase ab + 88#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
      TableBackingOwn m.Block h entries ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc)
    (Q := ptsToUninit (rmBase ab + 88#64) 32 ∗ ta.Pool (Pure.hashbrownNetBudget L) 0 0 sc)
    (F := ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
      ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
      ptsToU64 (rmBase ab + 72#64) .full cap ∗ R)
    ?_ ?_ ?_ (fun _ _ => by dsimp only [hbDropHdrQSpec]; rw [Nat.sub_self]; exact Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    rw [ab0_128_sub_20] at hArgs
    have hx0 : rb.x0 = rmBase ab + 88#64 := readArgs_c1 (Or.inl hArgs)
    dsimp only [hbDropHdrQSpec]
    refine Entails.trans (pure_sepConj_intro_left ⟨hx0, Nat.le_refl _, hinv.live⟩ ?_) (bupd_intro _)
    rw [← h88_16]; sep_perm
  · wp_erased_steps
    -- Call `hashbrown_with_capacity(cap, sret := rmBase ab + 88)`
    have hwc_ok := ops.with_capacity_ok (rmBase ab + 88#64) cap (Pure.hashbrownNetBudget L) 0 sc
    let newEntries := List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty
    refine wpOps_call_abi0 (cc := aapcs64Sret 1) (ctx := ctx) (sym := 20) (ccId := 11)
      (stackNeed := 128 + m.mallocStackNeed)
      (sig := aapcs64SretCallSig 1 (128 + m.mallocStackNeed) .sysv)
      (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64Sret 1 (128 + m.mallocStackNeed) .sysv)
      (hOk := hwc_ok) (hStack := Nat.le_refl _)
      (preP := ptsToUninit (rmBase ab + 88#64) 32 ∗ ta.Pool (Pure.hashbrownNetBudget L) 0 0 sc)
      (Q := U64MapOwn m.Block (rmBase ab + 88#64) newEntries [] ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost newEntries) (liveTableCount newEntries) sc)
      (F := ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
        ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
        ptsToU64 (rmBase ab + 72#64) .full cap ∗ R)
      ?_ ?_ ?_
      (fun _ _ => by dsimp only [hbWithCapacitySpec, newEntries]; rw [Nat.zero_add]; exact Entails.refl _) ?_
    · intro _ h
      simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, BitVec.add_zero] using h
    · sep_perm
    · intro rb hArgs
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] at hArgs
      rw [BitVec.zero_or, ab0_128_sub_20] at hArgs
      rcases readArgs_sret1 hArgs with ⟨hx0, hx8⟩
      dsimp only [hbWithCapacitySpec]
      exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hx8, hcap_le, hab_invs.tmp_ne,
        hab_invs.tmp_al8, hab_invs.tmp_bnd, by rw [Nat.zero_add]; exact hnew_live⟩ (Entails.refl _))
        (bupd_intro _)
    · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ u64MapOwn_open_hdrQ)) ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_left]
      refine sepExists_elim fun h' => ?_
      refine Entails.trans (Q := ⌜Pure.SwissTableInv newEntries h'.growthLeft.toNat h'.items.toNat ∧
        Pure.RefinesAssocMap newEntries []⌝ ∗ _) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hst', href'⟩ => ?_
      wp_erased_pure
      rw [ab0_128_neg20]
      wp_erased_load
      wp_erased_pure
      wp_erased_load
      wp_erased_pure
      rw [ab0_add_32]
      wp_erased_steps
      have hmap_new := pack_u64MapOwn_hdrQ (block := m.Block) h' hab_invs.map_ne hab_invs.map_al8 hab_invs.map_bnd hst' href'
      have h88_u := hdrQ_to_uninit (rmBase ab + 88#64) (rawMapHdrQ0 h') (rawMapHdrQ1 h')
      refine Entails.trans ?_ (hk newEntries ⟨List.nodup_nil, hnew_live,
        by rw [Pure.countP_isDeleted_replicate_empty]; exact Pure.weightInv_step_withCapacity consumed line.length,
        hinv.sc_eq⟩)
      refine Entails.trans (Q :=
        (ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h')) ∗
          ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h')) ∗
          TableBackingOwn m.Block h' newEntries) ∗
        (ptsTo (rmBase ab + 88#64) .full (leBytes128 (rawMapHdrQ0 h')) ∗
          ptsTo ((rmBase ab + 88#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h'))) ∗
        (ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost newEntries) (liveTableCount newEntries) sc ∗
          ptsToU64 (rmBase ab + 72#64) .full cap ∗ R)) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono hmap_new (sepConj_mono_left _ h88_u)) (by sep_perm)

/-- `len` arm (`Block 44` → `Block 45` → `Block 21`). -/
theorem rust_main_cmd_len_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n") false →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n")) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 44
        (blkWithX0ArgsV4 pl ab (rmBase ab + 24#64) nextPtr done nextLen) := by
  dsimp only [blkWithX0ArgsV4]
  rm_l2_enter
  have hlen_ok := ops.len_ok (rmBase ab + 24#64) entries mapM
  refine wpOps_call_abi1 (cc := aapcs64CallConv 1 1 0 0 false) (ctx := ctx) (sym := 15) (ccId := 7)
    (stackNeed := 0) (sig := CallSig.c 1 1 0 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 1 1 0 .sysv)
    (hOk := hlen_ok) (hStack := Nat.le_refl _)
    (preP := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (Q := fun r0 => ⌜r0 = BitVec.ofNat 64 mapM.length⌝ ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (F := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    have hx0 : rb.x0 = rmBase ab + 24#64 := readArgs_c1 (Or.inr hArgs)
    dsimp only [hbLenSpec]
    exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (bupd_intro _)
  · intro r0
    refine Entails.trans (Q := ⌜r0 = BitVec.ofNat 64 mapM.length⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
    wp_erased_steps
    have hout_eq : outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n" =
        outAcc ++ (formatDecimalNat (BitVec.ofNat 64 mapM.length).toNat ++ bytesOfString "\n") := by
      rw [map_length_toNat_of_inv hinv hcons hmax, List.append_assoc]
    refine Entails.trans (by sep_perm) (rust_main_print_u64_wp_v4
      (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
      (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
      (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
      (sc := sc) (outPre := outInit ++ outAcc) (v := BitVec.ofNat 64 mapM.length)
      (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
      (R := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗ R)
      hpl_cli hctx_cli hrs hstdout_invs
      (Entails.trans (by rw [hout_eq, List.append_assoc]; sep_perm)
        (hk ⟨hinv.nodup, hinv.live,
          Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
          by rw [hout_eq]; exact (isEmpty_append_nonempty (formatDecimal_nl_ne_nil _)).symm⟩)))

/-- `is_empty` arm (`Block 32` → `Block 21`). -/
theorem rust_main_cmd_is_empty_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_cli : CliHelpersPlacement pl) (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatBoolOut mapM.isEmpty) false →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatBoolOut mapM.isEmpty)) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 32
        (blkWithX0ArgsV4 pl ab (rmBase ab + 24#64) nextPtr done nextLen) := by
  dsimp only [blkWithX0ArgsV4]
  rm_l2_enter
  have he_ok := ops.is_empty_ok (rmBase ab + 24#64) entries mapM
  refine wpOps_call_abi1 (cc := aapcs64CallConv 1 1 0 0 false) (ctx := ctx) (sym := 10) (ccId := 7)
    (stackNeed := 0) (sig := CallSig.c 1 1 0 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 1 1 0 .sysv)
    (hOk := he_ok) (hStack := Nat.le_refl _)
    (preP := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (Q := fun r0 => ⌜r0 = (if mapM.isEmpty then 1#64 else 0#64)⌝ ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (F := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    have hx0 : rb.x0 = rmBase ab + 24#64 := readArgs_c1 (Or.inr hArgs)
    dsimp only [hbIsEmptySpec]
    exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (bupd_intro _)
  · intro r0
    refine Entails.trans (Q := ⌜r0 = (if mapM.isEmpty then 1#64 else 0#64)⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
    refine rust_main_print_bool_call
      (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
      (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
      (sc := sc) (F := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗ R)
      hpl_cli hctx_cli hrs (hfwd (outInit ++ outAcc)) hstdout_invs rfl (by sep_perm) ?_
    wp_erased_steps
    refine Entails.trans ?_ (hk ⟨hinv.nodup, hinv.live,
      Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
      (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩)
    rw [List.append_assoc]; sep_perm

/-- `clear` arm (`Block 47` → `Block 21`). -/
theorem rust_main_cmd_clear_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', entries'.length = entries.length →
      CliLoopPureInv L (consumed + (line.length + 1)) entries' [] outAcc sc →
      (U64MapOwn m.Block (rmBase ab + 24#64) entries' [] ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 47
        (blkWithX0ArgsV4 pl ab (rmBase ab + 24#64) nextPtr done nextLen) := by
  dsimp only [blkWithX0ArgsV4]
  rm_l2_enter
  have hclr_ok := ops.clear_ok (rmBase ab + 24#64) entries mapM
  refine wpOps_call_abi0 (cc := aapcs64CallConv 1 0 0 0 false) (ctx := ctx) (sym := 18) (ccId := 3)
    (stackNeed := 64) (sig := CallSig.c 1 0 64 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 1 0 64 .sysv)
    (hOk := hclr_ok) (hStack := Nat.le_refl _)
    (preP := U64MapOwn m.Block (rmBase ab + 24#64) entries mapM)
    (Q := ∃ₛ entries' : List Pure.BucketEntry,
      ⌜entries'.length = entries.length ∧
        entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted⌝ ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries' [])
    (F := R) ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    have hx0 : rb.x0 = rmBase ab + 24#64 := readArgs_c1 (Or.inl hArgs)
    dsimp only [hbClearSpec]
    exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (bupd_intro _)
  · rw [sepExists_sepConj_left]; refine sepExists_elim fun entries' => ?_
    refine Entails.trans (Q := ⌜entries'.length = entries.length ∧
      entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hlen', hdel'⟩ => ?_
    wp_erased_steps
    refine Entails.trans (by sep_perm) (hk entries' hlen' ⟨List.nodup_nil,
      by rw [liveTableCost_of_length_eq hlen']; exact hinv.live,
      Pure.weightInv_step_clear hinv.weight hdel' line.length, hinv.sc_eq⟩)

/-- Invalid command arm (`Block 35` → `Block 21`). -/
theorem rust_main_cmd_invalid_wp_v4 [SepPersistent ctx]
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc errInit errAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextPtr done nextLen : BitVec 64} {R : SepProp}
    (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvsV4 ab)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM outAcc sc →
      ((|==> ptsToUninit (ab 1) 8) ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        stderrStream (errInit ++ (errAcc ++ bytesOfString "error: invalid command\n")) ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
    ((|==> ptsToUninit (ab 1) 8) ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream (errInit ++ errAcc) ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) 35 (blk21ArgsV4 pl ab nextPtr done nextLen) := by
  dsimp only [blk21ArgsV4]
  rm_l2_steps
  rw [ab0_128_add_24, hab_invs.ab1_eq]
  refine wpOps_store_bupd_erased (A := arm64V4Arch) (a := ab 1)
    (F := StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
    (hAddr := rfl)
    (hBupd := by
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      change _ ⊢ ptsToUninit (ab 1) 8 ∗ _; sep_perm) ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE]
  change (ptsToU64 (ab 1) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗ _) ⊢ _
  have hro_inv : ctx ⊢ RODataAtomLoaded invalidCmdMsgAtom pl :=
    Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
  have herr_ok := stderr_write_all_ro_ok (onExit := onExit) invalidCmdMsgAtom
    (ab 1) tp tid .full dqTp dqTid dqLse lseFlag (errInit ++ errAcc) hpl_err hctx_err hro_inv
  refine wpOps_call_abi1 (cc := aapcs64CallConv 3 1 0 0 false) (ctx := ctx) (sym := 12) (ccId := 8)
    (stackNeed := 256) (sig := CallSig.c 3 1 256 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 3 1 256 .sysv)
    (hOk := herr_ok) (hStack := Nat.le_refl _)
    (preP := ptsToU64 (ab 1) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc))
    (Q := fun r0 => ⌜r0 = 0#64⌝ ∗
      ptsToU64 (ab 1) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream ((errInit ++ errAcc) ++ invalidCmdMsgAtom.bytes))
    (F := ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗ R)
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero, stderrWriteAllSym] using h
  · dsimp only [StdoutCliEnv]; sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    rw [BitVec.zero_or] at hArgs
    rcases readArgs_c3 (Or.inr (Or.inl hArgs)) with ⟨hx0, hx1, hx2⟩
    dsimp only [stderrWriteAllRoSpec]
    exact Entails.trans (pure_sepConj_intro_left
      ⟨hx0, hx1, by rw [hx2]; decide, hab_invs.err_al8, hstdout_invs⟩ (Entails.refl _)) (bupd_intro _)
  · intro r0
    refine Entails.trans (Q := ⌜r0 = 0#64⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
    wp_erased_steps
    wp_erased_split hbr
    · refine Entails.trans ?_ (hk ⟨hinv.nodup, hinv.live,
        Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length, hinv.sc_eq⟩)
      dsimp only [StdoutCliEnv]
      rw [(by decide : invalidCmdMsgAtom.bytes = bytesOfString "error: invalid command\n"),
        List.append_assoc]
      refine Entails.trans (Q := ptsToU64 (ab 1) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗ _)
        (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ (rm_ptsToU64_to_uninit _ _)) (by sep_perm)
    · simp at hbr

/-! ## 3. Shallow `RegionLiftTerm` Single-Line Dispatch (`Blocks 28..49` → `Block 21`) -/

private theorem pack_loop_world_cmd
    {L : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outInit outAcc errInit errAcc : List (BitVec 8)}
    {st : MemState} {Cmd uRest F : SepProp}
    (hcmd24 : Cmd ⊢ |==> ptsToUninit (rmBase ab + 64#64) 24) :
    (Cmd ∗ interp (L := rmAtomIpm) st ∗
      U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
      ptsToUninit (rmBase ab + 56#64) 8 ∗
      (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗
      (|==> ptsToUninit (ab 1) 8) ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream (errInit ++ errAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      uRest ∗ F) ⊢
    (interpWorld (L := rmAtomIpm) sepPropState
        ⟨st, RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
          L entries mapM sc outInit outAcc errInit errAcc ∗ uRest⟩ ∗ F) := by
  rw [interpWorld_atom_eq, sepPropState_interp]
  dsimp only [RustMainLoopRes]
  exact Entails.trans (sepConj_mono_left _ hcmd24) (by sep_perm)

/-- Single-line `parse_command` (`wpOps_call_parseCommand_world` via `parseCommandSummary`) and
    9-way tag dispatch (`Blocks 28..49` → `Block 21`) lifted as a `RegionLiftTerm` over
    `WorldState SepProp` (`w.mem = stdinBufMem origPtr origStdin` framed untouched by `rfl`). -/
theorem rust_main_exec_line_region [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    (origPtr : BitVec 64) (origStdin : List (BitVec 8)) (outInit errInit : List (BitVec 8))
    (uRest : SepProp) (pos lineLen consumed : Nat)
    (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool)
    (outAcc errAcc : List (BitVec 8)) (nextPtr done nextLen : BitVec 64)
    (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvsV4 ab)
    (hOrigBnd : origPtr.toNat + origStdin.length ≤ 2 ^ 64)
    (hSliceBnd : pos + lineLen ≤ origStdin.length)
    (hLineNe : origPtr + BitVec.ofNat 64 pos ≠ 0#64)
    (hLineBnd : (origPtr + BitVec.ofNat 64 pos).toNat + lineLen < 2 ^ 64)
    (hinv : CliLoopPureInv origStdin.length consumed entries mapM outAcc sc)
    (hcons : consumed ≤ origStdin.length) (hmax : origStdin.length ≤ HashbrownCliMaxStdin) :
    let line := (origStdin.drop pos).take lineLen
    let step := Pure.evalCliStep (mapM, outAcc, errAcc) line
    RegionLiftTerm arm64V4Arch .erased
      (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
      post tailPost (fun out _ => onExit out) sepPropState
      { entry := 28,
        bodyBlocks := [20, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
        exits := [21] }
      (fun args w =>
        args = blk28ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 64 lineLen)
          nextPtr done nextLen ∧
        w = ⟨stdinBufMem origPtr origStdin,
          RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
            origStdin.length entries mapM sc outInit outAcc errInit errAcc ∗ uRest⟩)
      (fun exitBlk exitArgs w' =>
        exitBlk = 21 ∧ exitArgs = blk21ArgsV4 pl ab nextPtr done nextLen ∧
        ∃ (entries' : List Pure.BucketEntry) (sc' : Bool),
          CliLoopPureInv origStdin.length (consumed + (line.length + 1)) entries' step.1 step.2.1 sc' ∧
          w' = ⟨stdinBufMem origPtr origStdin,
            RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
              origStdin.length entries' step.1 sc' outInit step.2.1 errInit step.2.2 ∗ uRest⟩) := by
  intro line step
  let st0 := stdinBufMem origPtr origStdin
  let o0 := stdinBufOrigin origPtr origStdin.length
  let s0 : Slice := { origin := 0, off := pos, len := lineLen }
  have hReadEq : st0.readSlice s0 = line := rfl
  intro args w F ⟨hArgs, hW⟩ hExit
  subst hArgs; subst hW
  dsimp only [blk28ArgsV4]
  rm_l2_steps
  rw [ab0_128_sub_38]
  -- Call `parse_command` via `wpOps_call_parseCommand_world` (framing `st0` by `rfl`!)
  refine Entails.trans
    (Q := interpWorld (L := rmAtomIpm) sepPropState
      ⟨st0, (|==> ptsToUninit (rmBase ab + 64#64) 24) ∗
        (U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
          ptsToUninit (rmBase ab + 56#64) 8 ∗
          (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗
          (|==> ptsToUninit (ab 1) 8) ∗
          StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
          StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
          BssDataAtomInit stderrInstanceDataAtom pl ∗
          stderrStream (errInit ++ errAcc) ∗
          ta.Pool (Pure.hashbrownNetBudget origStdin.length)
            (liveTableCost entries) (liveTableCount entries) sc ∗ uRest)⟩ ∗ F)
    (by dsimp only [interpWorld, sepPropState, id, RustMainLoopRes]
        change (interp (L := rmAtomIpm) st0 ∗ _) ∗ F ⊢ (interp (L := rmAtomIpm) st0 ∗ _) ∗ F
        sep_perm) ?_
  refine wpOps_call_parseCommand_world (st := st0) (outPtr := rmBase ab + 64#64)
    (s := s0) (o := o0) rfl hOrigBnd hSliceBnd (stdinBufMem_wellSized origPtr origStdin)
    hLineNe hLineBnd hab_invs.cmd_al8 hab_invs.cmd_bnd hpl_cli hctx_cli rfl ?_
  rw [hReadEq, interpWorld_atom_eq, sepPropState_interp, cliCmdSlotOwn_split]
  dsimp only
  wp_erased_pure
  rw [ab0_128_neg38]
  wp_erased_steps
  wp_erased_split h1
  · -- `tag ≤s 2` → Block 33
    rm_l2_steps
    wp_erased_split h2
    · -- `0 <s tag` → Block 39
      rm_l2_steps
      wp_erased_split h3
      · -- `tag ≠ 1` → `remove k` (Block 20)
        rcases cliCmd_of_remove h1 h2 (bne_iff_ne.mp h3) with ⟨k, hcmd⟩
        have hstep : step = (cliMapErase k mapM, outAcc, errAcc) := by
          dsimp only [step, Pure.evalCliStep]; rw [hcmd]; dsimp only; rw [pure_assocErase_eq]
        rw [hcmd]; dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_remove_wp_v4
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := interp (L := rmAtomIpm) st0 ∗
            ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some (.remove k))) ∗
            ptsToUninit (rmBase ab + 80#64) 8 ∗ ptsToUninit (rmBase ab + 56#64) 8 ∗
            (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ (|==> ptsToUninit (ab 1) 8) ∗
            StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗
            ta.Pool (Pure.hashbrownNetBudget origStdin.length)
              (liveTableCost entries) (liveTableCount entries) sc ∗ uRest ∗ F)
          ops hcmd hinv fun entries' hlen' hinv' => by
            refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries', sc,
              by rw [hstep]; exact hinv', rfl⟩)
            rw [hstep, ← liveTableCost_of_length_eq hlen', ← liveTableCount_of_length_eq hlen']
            refine Entails.trans ?_ (pack_loop_world_cmd
              (bupd_uninit24_of_u64_u64_uninit8 (rmBase ab + 64#64)
                (cliCmdTag (some (.remove k))) k))
            rw [ab0_64_8, ab0_64_16]; sep_perm)
      · -- `tag = 1` → `get k` (Block 40)
        rcases cliCmd_of_get h1 h2 h3 with ⟨k, hcmd⟩
        have hstep : step = (mapM, outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM), errAcc) := by
          dsimp only [step, Pure.evalCliStep]; rw [hcmd]
        rw [hcmd]; dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_get_wp_v4
          (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
          (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
          (outInit := outInit) (line := line) (k := k)
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := interp (L := rmAtomIpm) st0 ∗
            ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some (.get k))) ∗
            ptsToUninit (rmBase ab + 80#64) 8 ∗ ptsToUninit (rmBase ab + 56#64) 8 ∗
            (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ (|==> ptsToUninit (ab 1) 8) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ uRest ∗ F)
          ops hpl_cli hctx_cli hrs hfwd hstdout_invs hinv fun hinv' => by
            refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries, false,
              by rw [hstep]; exact hinv', rfl⟩)
            rw [hstep]
            refine Entails.trans ?_ (pack_loop_world_cmd
              (bupd_uninit24_of_u64_u64_uninit8 (rmBase ab + 64#64)
                (cliCmdTag (some (.get k))) k))
            rw [ab0_64_8, ab0_64_16]; sep_perm)
    · -- `tag ≤s 0` → Block 34
      rm_l2_steps
      wp_erased_split h3
      · -- `tag + 1 ≠ 0` → `insert k v` (Block 46)
        rcases cliCmd_of_insert h1 h2 (bne_iff_ne.mp h3) with ⟨k, v, hcmd⟩
        have hstep : step = (cliMapInsert k v mapM, outAcc, errAcc) := by
          dsimp only [step, Pure.evalCliStep]; rw [hcmd]; dsimp only; rw [pure_assocInsert_eq]
        rw [hcmd]; dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_insert_wp_v4
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := interp (L := rmAtomIpm) st0 ∗
            ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some (.insert k v))) ∗
            ptsToUninit (rmBase ab + 56#64) 8 ∗
            (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ (|==> ptsToUninit (ab 1) 8) ∗
            StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ uRest ∗ F)
          ops hcmd hinv hcons hmax fun entries' hinv' => by
            refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries', sc,
              by rw [hstep]; exact hinv', rfl⟩)
            rw [hstep]
            refine Entails.trans ?_ (pack_loop_world_cmd
              (bupd_uninit24_of_u64_u64_u64 (rmBase ab + 64#64)
                (cliCmdTag (some (.insert k v))) k v))
            rw [ab0_64_8, ab0_64_16]; sep_perm)
      · -- `tag = -1` → invalid (Block 35)
        have hcmd := cliCmd_of_none h1 h2 h3
        have hstep : step = (mapM, outAcc, errAcc ++ bytesOfString "error: invalid command\n") := by
          dsimp only [step, Pure.evalCliStep]; rw [hcmd]
        rw [hcmd]; dsimp only [cliCmdTail]
        refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_invalid_wp_v4
          (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
          (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
          (errInit := errInit) (errAcc := errAcc) (line := line)
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := interp (L := rmAtomIpm) st0 ∗
            U64MapOwn m.Block (rmBase ab + 24#64) entries mapM ∗
            ptsToUninit (rmBase ab + 56#64) 8 ∗
            ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag none) ∗
            ptsToUninit ((rmBase ab + 64#64) + 8#64) 16 ∗
            (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
            ta.Pool (Pure.hashbrownNetBudget origStdin.length)
              (liveTableCost entries) (liveTableCount entries) sc ∗ uRest ∗ F)
          hpl_err hctx_cli hctx_err hstdout_invs hab_invs hinv fun hinv' => by
            refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries, sc,
              by rw [hstep]; exact hinv', rfl⟩)
            rw [hstep]
            refine Entails.trans ?_ (pack_loop_world_cmd
              (bupd_uninit24_of_u64_uninit16 (rmBase ab + 64#64) (cliCmdTag none)))
            sep_perm)
  · -- `tag >s 2` → Block 29
    rm_l2_steps
    wp_erased_split h2
    · -- `tag ≤s 4` → Block 42
      rm_l2_steps
      wp_erased_split h3
      · -- `tag ≠ 3` → `with_capacity cap` (Block 48)
        rcases cliCmd_of_withCap h1 h2 (bne_iff_ne.mp h3) with ⟨cap, hcmd⟩
        have hstep : step = ([], outAcc, errAcc) := by
          dsimp only [step, Pure.evalCliStep]; rw [hcmd]
        rw [hcmd]; dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_with_cap_wp_v4
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := interp (L := rmAtomIpm) st0 ∗
            ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some (.withCapacity cap))) ∗
            ptsToUninit (rmBase ab + 80#64) 8 ∗ ptsToUninit (rmBase ab + 56#64) 8 ∗
            (|==> ptsToUninit (ab 1) 8) ∗
            StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ uRest ∗ F)
          ops hab_invs hcmd hinv fun entries' hinv' => by
            refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries', sc,
              by rw [hstep]; exact hinv', rfl⟩)
            rw [hstep]
            refine Entails.trans ?_ (pack_loop_world_cmd
              (bupd_uninit24_of_u64_u64_uninit8 (rmBase ab + 64#64)
                (cliCmdTag (some (.withCapacity cap))) cap))
            rw [ab0_64_8, ab0_64_16]; sep_perm)
      · -- `tag = 3` → `contains k` (Block 43)
        rcases cliCmd_of_contains h1 h2 h3 with ⟨k, hcmd⟩
        have hstep : step = (mapM, outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome, errAcc) := by
          dsimp only [step, Pure.evalCliStep]; rw [hcmd]
        rw [hcmd]; dsimp only [cliCmdTail]; rw [ab0_64_8, ab0_64_16]
        refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_contains_wp_v4
          (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
          (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
          (outInit := outInit) (line := line) (k := k)
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := interp (L := rmAtomIpm) st0 ∗
            ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some (.contains k))) ∗
            ptsToUninit (rmBase ab + 80#64) 8 ∗ ptsToUninit (rmBase ab + 56#64) 8 ∗
            (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ (|==> ptsToUninit (ab 1) 8) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ uRest ∗ F)
          ops hpl_cli hctx_cli hrs hfwd hstdout_invs hinv fun hinv' => by
            refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries, false,
              by rw [hstep]; exact hinv', rfl⟩)
            rw [hstep]
            refine Entails.trans ?_ (pack_loop_world_cmd
              (bupd_uninit24_of_u64_u64_uninit8 (rmBase ab + 64#64)
                (cliCmdTag (some (.contains k))) k))
            rw [ab0_64_8, ab0_64_16]; sep_perm)
    · -- `tag >s 4` → Block 30
      rm_l2_steps
      rw [ab0_add_32]
      wp_erased_split h3
      · -- `tag = 5` → `len` (Block 44)
        have hcmd := cliCmd_of_len h1 h2 (beq_iff_eq.mp h3)
        have hstep : step = (mapM, outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n", errAcc) := by
          dsimp only [step, Pure.evalCliStep]; rw [hcmd]
        rw [hcmd]; dsimp only [cliCmdTail]
        refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_len_wp_v4
          (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
          (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
          (outInit := outInit) (line := line)
          (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
          (R := interp (L := rmAtomIpm) st0 ∗
            ptsToUninit (rmBase ab + 56#64) 8 ∗
            ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some .len)) ∗
            ptsToUninit ((rmBase ab + 64#64) + 8#64) 16 ∗
            (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ (|==> ptsToUninit (ab 1) 8) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ uRest ∗ F)
          ops hpl_cli hctx_cli hrs hstdout_invs hinv hcons hmax fun hinv' => by
            refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries, false,
              by rw [hstep]; exact hinv', rfl⟩)
            rw [hstep]
            refine Entails.trans ?_ (pack_loop_world_cmd
              (bupd_uninit24_of_u64_uninit16 (rmBase ab + 64#64) (cliCmdTag (some .len))))
            sep_perm)
      · -- `tag ≠ 5` → Block 31
        rm_l2_steps
        wp_erased_split h4
        · -- `tag ≠ 6` → `clear` (Block 47)
          have hcmd := cliCmd_of_clear h1 h2 h3 (bne_iff_ne.mp h4)
          have hstep : step = ([], outAcc, errAcc) := by
            dsimp only [step, Pure.evalCliStep]; rw [hcmd]
          rw [hcmd]; dsimp only [cliCmdTail]
          refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_clear_wp_v4
            (line := line) (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := interp (L := rmAtomIpm) st0 ∗
              ptsToUninit (rmBase ab + 56#64) 8 ∗
              ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some .clear)) ∗
              ptsToUninit ((rmBase ab + 64#64) + 8#64) 16 ∗
              (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ (|==> ptsToUninit (ab 1) 8) ∗
              StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
              StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
              BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗
              ta.Pool (Pure.hashbrownNetBudget origStdin.length)
                (liveTableCost entries) (liveTableCount entries) sc ∗ uRest ∗ F)
            ops hinv fun entries' hlen' hinv' => by
              refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries', sc,
                by rw [hstep]; exact hinv', rfl⟩)
              rw [hstep, ← liveTableCost_of_length_eq hlen', ← liveTableCount_of_length_eq hlen']
              refine Entails.trans ?_ (pack_loop_world_cmd
                (bupd_uninit24_of_u64_uninit16 (rmBase ab + 64#64) (cliCmdTag (some .clear))))
              sep_perm)
        · -- `tag = 6` → `is_empty` (Block 32)
          have hcmd := cliCmd_of_isEmpty h1 h2 h3 h4
          have hstep : step = (mapM, outAcc ++ Pure.formatBoolOut mapM.isEmpty, errAcc) := by
            dsimp only [step, Pure.evalCliStep]; rw [hcmd]
          rw [hcmd]; dsimp only [cliCmdTail]
          refine Entails.trans (by unfold ptsToU64; sep_perm) (rust_main_cmd_is_empty_wp_v4
            (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid) (dqLse := dqLse) (lseFlag := lseFlag)
            (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
            (outInit := outInit) (line := line)
            (nextPtr := nextPtr) (done := done) (nextLen := nextLen)
            (R := interp (L := rmAtomIpm) st0 ∗
              ptsToUninit (rmBase ab + 56#64) 8 ∗
              ptsToU64 (rmBase ab + 64#64) .full (cliCmdTag (some .isEmpty)) ∗
              ptsToUninit ((rmBase ab + 64#64) + 8#64) 16 ∗
              (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ (|==> ptsToUninit (ab 1) 8) ∗
              BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ uRest ∗ F)
            ops hpl_cli hctx_cli hrs hfwd hstdout_invs hinv fun hinv' => by
              refine Entails.trans ?_ (hExit 21 _ _ (by simp) ⟨rfl, rfl, entries, false,
                by rw [hstep]; exact hinv', rfl⟩)
              rw [hstep]
              refine Entails.trans ?_ (pack_loop_world_cmd
                (bupd_uninit24_of_u64_uninit16 (rmBase ab + 64#64) (cliCmdTag (some .isEmpty))))
              sep_perm)

end CmdArms

end

end CaseStudies.Hashbrown.Proofs.V4
