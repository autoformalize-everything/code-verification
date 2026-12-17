/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.RustMain
public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.V4.RustMainV4Env
import CaseStudies.Hashbrown.Proofs.V4.RustMainPrescanV4
import CaseStudies.Hashbrown.Proofs.V4.RustMainDispatchV4
import CaseStudies.Hashbrown.Proofs.V4.ShallowHelpers
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus

/-!
# ProofLib V4 Shallow Proof of `hashbrown_cli::main` (`CaseStudies.Hashbrown.Proofs.V4.RustMainTop`)

Layout-generic verification of `rustMainAtom` (`896` B, `224` insns, `57` blocks) directly over
`CaseStudies.Hashbrown.Generated.V4.CliRustMainV4.cliRustMain_l2` via `ProofLib.V4.Shallow`:
- Entry via `abiCallOk_of_regionLiftTerm_noTpidrWith` + `cliRustMain_lowerSoundWith` (zero `tpidrOwn`),
- Stdin buffer modeled as `WorldState SepProp` (`stdinBufMem` in `w.mem`, runtime resources in `w.user`),
- Prescan (`RustMainPrescanV4`) and command loop (`RegionLiftTerm` + `regionLiftTerm_loop` / `regionLiftTerm_seq`)
  composed cleanly, preserving `rust_main_atom_ok` and `@[fn_spec] rust_main_sym_ok`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow CaseStudies.Hashbrown.Generated.V4.CliRustMainV4

private abbrev emptyMemState : MemState := { origins := [], bytes := fun _ => [] }
private theorem interp_emptyMemState : interp (L := rmAtomIpm) emptyMemState = emp := rfl

private theorem take_drop_take_eq {bs : List (BitVec 8)} {bodyLen pos k : Nat}
    (hBody : bodyLen ≤ bs.length) (hk : pos + k ≤ bodyLen) :
    ((bs.take bodyLen).drop pos).take k = (bs.drop pos).take k :=
  List.ext_getElem (by simp; omega) fun i h1 h2 => by simp [List.getElem_take, List.getElem_drop]

private theorem take_drop_eq_drop_take {bs : List (BitVec 8)} {bodyLen pos : Nat}
    (hBody : bodyLen ≤ bs.length) (hPos : pos ≤ bodyLen) :
    (bs.take bodyLen).drop pos = (bs.drop pos).take (bodyLen - pos) :=
  List.ext_getElem (by simp; omega) fun i h1 h2 => by simp [List.getElem_take, List.getElem_drop]

private theorem ptr_add_ne_zero {p : BitVec 64} {n : Nat}
    (hp : p ≠ 0#64) (hbnd : p.toNat + n < 2 ^ 64) : p + BitVec.ofNat 64 n ≠ 0#64 := fun hz => by
  have hpos : 0 < p.toNat := Nat.pos_of_ne_zero fun h0 => hp (BitVec.eq_of_toNat_eq h0)
  have ht := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem ptr_add_toNat_eq {p : BitVec 64} {n : Nat} (hbnd : p.toNat + n < 2 ^ 64) :
    (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Static per-run resources kept intact across the prescan and command loops (excluding `ptsTo finalPtr`). -/
private abbrev StdinBufFrame {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (dqPanic : Dfrac)
    (origStdin : List (BitVec 8)) (finalPtr : BitVec 64) (finalCap : Nat) : SepProp :=
  ptsToUninit (ab 0) 8 ∗
  ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
  ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
  ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
  ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
  (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
  StdinInstanceReady pl m ∗
  ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
  stdinStream []

/-! ## 1. Shallow `RegionLiftTerm` Command Loop (`Blocks 20..49` → `Block 50`) & Loop Exit (`Block 50`) -/

section Drivers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
  {rs : RustStdIface onExit pl m}
  {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse : Dfrac} {lseFlag : BitVec 8}
  {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}

/-- Full command-processing loop (`Blocks 20..49` → `Block 50`) via `RegionLiftTerm` +
    `regionLiftTerm_loop` + `regionLiftTerm_seq`, composing `rust_main_cmd_scan_region`
    and `rust_main_exec_line_region` over `WorldState SepProp`. -/
private theorem rust_main_cmd_loop_region [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta)
    (origPtr : BitVec 64) (origStdin outInit errInit : List (BitVec 8))
    (bodyLen : Nat) (uRest : SepProp)
    (fin : CliMap × List (BitVec 8) × List (BitVec 8))
    (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvsV4 ab)
    (hPtrNe : origPtr ≠ 0#64) (hOrigLt : origPtr.toNat + origStdin.length < 2 ^ 64)
    (hBody : bodyLen ≤ origStdin.length) (hMax : origStdin.length ≤ HashbrownCliMaxStdin) :
    RegionLiftTerm arm64V4Arch .erased
      (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
      post tailPost (fun out _ => onExit out) sepPropState
      { entry := 22,
        bodyBlocks := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
          39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
        exits := [50] }
      (fun args w =>
        ∃ (pos consumed : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool)
          (outAcc errAcc : List (BitVec 8)),
          pos ≤ bodyLen ∧ consumed + (bodyLen - pos) ≤ origStdin.length ∧
          CliLoopPureInv origStdin.length consumed entries mapM outAcc sc ∧
          (Pure.splitOnByte 0x0a#8 ((origStdin.take bodyLen).drop pos)).foldl
            Pure.evalCliStep (mapM, outAcc, errAcc) = fin ∧
          args = blk22ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 64 (bodyLen - pos)) ∧
          w = ⟨stdinBufMem origPtr origStdin,
            RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
              origStdin.length entries mapM sc outInit outAcc errInit errAcc ∗ uRest⟩)
      (fun exitBlk exitArgs w' =>
        exitBlk = 50 ∧ exitArgs = [.int .w64 (ab 0 + 128#64)] ∧
        ∃ (consumedFin : Nat) (entriesFin : List Pure.BucketEntry) (scFin : Bool),
          CliLoopPureInv origStdin.length consumedFin entriesFin fin.1 fin.2.1 scFin ∧
          w' = ⟨stdinBufMem origPtr origStdin,
            RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
              origStdin.length entriesFin fin.1 scFin outInit fin.2.1 errInit fin.2.2 ∗ uRest⟩) := by
  have hOrigBnd : origPtr.toNat + origStdin.length ≤ 2 ^ 64 := Nat.le_of_lt hOrigLt
  have hLt64 : origStdin.length < 2 ^ 64 := by dsimp only [HashbrownCliMaxStdin] at hMax; omega
  refine regionLiftTerm_loop _ (fun args _ => (args.getD 2 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨pos, consumed, entries, mapM, sc, outAcc, errAcc,
    hPosLe, hCons, hInv, hFin, hArgs, hW⟩, hMeas⟩ hExit
  subst hArgs; subst hW
  have hMeasVal : meas = bodyLen - pos := by
    rw [← hMeas]
    dsimp only [blk22ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let w0 : WorldState SepProp := ⟨stdinBufMem origPtr origStdin,
    RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
      origStdin.length entries mapM sc outInit outAcc errInit errAcc ∗ uRest⟩
  let rem := (origStdin.take bodyLen).drop pos
  have hRemLen : rem.length = bodyLen - pos := take_drop_length_eq hBody
  have hScan := rust_main_cmd_scan_region (onExit := onExit) (pl := pl)
    (envCtx := rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs))
    (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
    w0 origPtr origStdin bodyLen pos rfl hOrigBnd hBody hLt64
  dsimp only at hScan
  let rvLoopOut : RegionView :=
    { entry := 22,
      bodyBlocks := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
        39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
      exits := [22, 50] }
  let rvExec : RegionView :=
    { entry := 28,
      bodyBlocks := [20, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
      exits := [21] }
  let rvExecOut : RegionView :=
    { entry := 28,
      bodyBlocks := [20, 21, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
      exits := [22, 50] }
  let loopStepPost : RegionPost SepProp := fun b a' w' =>
    (b = 22 ∧
      (∃ (pos' consumed' : Nat) (entries' : List Pure.BucketEntry) (mapM' : CliMap) (sc' : Bool)
        (outAcc' errAcc' : List (BitVec 8)),
        pos' ≤ bodyLen ∧ consumed' + (bodyLen - pos') ≤ origStdin.length ∧
        CliLoopPureInv origStdin.length consumed' entries' mapM' outAcc' sc' ∧
        (Pure.splitOnByte 0x0a#8 ((origStdin.take bodyLen).drop pos')).foldl
          Pure.evalCliStep (mapM', outAcc', errAcc') = fin ∧
        a' = blk22ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos') (BitVec.ofNat 64 (bodyLen - pos')) ∧
        w' = ⟨stdinBufMem origPtr origStdin,
          RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
            origStdin.length entries' mapM' sc' outInit outAcc' errInit errAcc' ∗ uRest⟩) ∧
      (a'.getD 2 (.int .w64 0#64)).as64.toNat < meas) ∨
    (b ∈ ([50] : List BlockId) ∧ b = 50 ∧ a' = [.int .w64 (ab 0 + 128#64)] ∧
      ∃ (consumedFin : Nat) (entriesFin : List Pure.BucketEntry) (scFin : Bool),
        CliLoopPureInv origStdin.length consumedFin entriesFin fin.1 fin.2.1 scFin ∧
        w' = ⟨stdinBufMem origPtr origStdin,
          RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
            origStdin.length entriesFin fin.1 scFin outInit fin.2.1 errInit fin.2.2 ∗ uRest⟩)
  -- Shared `Block 28..49 → Block 21` step for both `done = 0` (back-edge `22`) and `done = 1` (exit `50`)
  let runLineAndBranch (lineLen : Nat) (nextPtr done nextLen : BitVec 64)
      (hSl : pos + lineLen ≤ origStdin.length)
      (hB21 : ∀ (entries' : List Pure.BucketEntry) (sc' : Bool) (F21 : SepProp)
          (hExit21 : ∀ b a' w', b ∈ rvExecOut.exits → loopStepPost b a' w' →
            (interpWorld (L := rmAtomIpm) sepPropState w' ∗ F21) ⊢
              wpBlockTerm arm64V4Arch .erased
                (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
                post tailPost (fun out _ => onExit out) b a'),
          let step := Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take lineLen)
          CliLoopPureInv origStdin.length
            (consumed + (((origStdin.drop pos).take lineLen).length + 1)) entries' step.1 step.2.1 sc' →
          (interpWorld (L := rmAtomIpm) sepPropState
              ⟨stdinBufMem origPtr origStdin,
                RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
                  origStdin.length entries' step.1 sc' outInit step.2.1 errInit step.2.2 ∗ uRest⟩ ∗ F21) ⊢
            wpBlockTerm arm64V4Arch .erased
              (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
              post tailPost (fun out _ => onExit out) 21 (blk21ArgsV4 pl ab nextPtr done nextLen)) :
      RegionLiftTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        post tailPost (fun out _ => onExit out) sepPropState rvExecOut
        (fun a w' =>
          a = blk28ArgsV4 pl ab (origPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 64 lineLen)
            nextPtr done nextLen ∧ w' = w0)
        loopStepPost := by
    have hExec := rust_main_exec_line_region (onExit := onExit) (pl := pl) (ctx := ctx)
      (m := m) (ta := ta) (rs := rs)
      (tp := tp) (tid := tid) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
      (dqLse := dqLse) (lseFlag := lseFlag) (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
      ops origPtr origStdin outInit errInit uRest pos lineLen consumed entries mapM sc outAcc errAcc
      nextPtr done nextLen hpl_cli hpl_err hctx_cli hctx_err hrs hfwd hstdout_invs hab_invs
      hOrigBnd hSl (ptr_add_ne_zero hPtrNe (by omega)) (by rw [ptr_add_toNat_eq (by omega)]; omega)
      hInv (by omega) hMax
    dsimp only at hExec
    exact regionLiftTerm_seq (rv₁ := rvExec) (rvOut := rvExecOut) (exitPost := loopStepPost)
      rfl hExec fun b21 hb21 => by
      simp only [rvExec, List.mem_singleton] at hb21; subst hb21
      intro a21 w21 F21 ⟨_, hA21, entries', sc', hInv', hW21⟩ hExit21
      subst hA21; subst hW21
      exact hB21 entries' sc' F21 hExit21 hInv'
  have hStep := regionLiftTerm_seq
    (rv₁ := { entry := 22, bodyBlocks := [22, 23, 24, 25, 26, 27], exits := [28] })
    (rvOut := rvLoopOut) (exitPost := loopStepPost) rfl hScan fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb
    intro a28 w28 F28 ⟨_, hW28, hRes⟩ hExit28
    subst hW28
    rcases hRes with ⟨k, hk_lt, hsplit, hA28⟩ | ⟨hsplit, nextPtr, nextLen, hA28⟩
    · change k < rem.length at hk_lt
      change Pure.splitOnByte 0x0a#8 rem = rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) at hsplit
      have hLineEq : (origStdin.drop pos).take k = rem.take k := (take_drop_take_eq hBody (by omega)).symm
      have hLineLen : ((origStdin.drop pos).take k).length = k :=
        List.length_take_of_le (by rw [List.length_drop]; omega)
      have hDropLen : (rem.drop (k + 1)).length = bodyLen - (pos + k + 1) := by
        rw [List.length_drop, hRemLen]; omega
      rw [hDropLen] at hA28
      refine runLineAndBranch k (origPtr + BitVec.ofNat 64 (pos + k + 1)) 0#64
        (BitVec.ofNat 64 (bodyLen - (pos + k + 1))) (by omega)
        (fun entries' sc' F21 hExit21 hInv' => by
          dsimp only [blk21ArgsV4]
          rm_l2_steps
          wp_erased_split hdone
          · simp at hdone
          · have hFin' : (Pure.splitOnByte 0x0a#8 ((origStdin.take bodyLen).drop (pos + k + 1))).foldl
                Pure.evalCliStep
                ((Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take k)).1,
                 (Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take k)).2.1,
                 (Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take k)).2.2) = fin := by
              rw [← hFin, show (origStdin.take bodyLen).drop pos = rem from rfl, hsplit,
                List.foldl_cons, hLineEq, take_drop_drop_eq]
            rw [hLineLen] at hInv'
            rw [BitVec.zero_or]
            refine hExit21 22 _ _ (by simp [rvExecOut]) (Or.inl ⟨rfl,
              ⟨pos + k + 1, consumed + (k + 1), entries',
                (Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take k)).1, sc',
                (Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take k)).2.1,
                (Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take k)).2.2,
                by omega, by omega, hInv', hFin', rfl, rfl⟩, ?_⟩)
            dsimp only [blk22ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        a28 w0 F28 ⟨hA28, rfl⟩ hExit28
    · change Pure.splitOnByte 0x0a#8 rem = [rem] at hsplit
      have hLineEq : (origStdin.drop pos).take (bodyLen - pos) = rem :=
        (take_drop_eq_drop_take hBody hPosLe).symm
      have hStepEq : Pure.evalCliStep (mapM, outAcc, errAcc) ((origStdin.drop pos).take (bodyLen - pos)) = fin := by
        rw [← hFin, show (origStdin.take bodyLen).drop pos = rem from rfl, hsplit,
          List.foldl_cons, List.foldl_nil, hLineEq]
      rw [hRemLen] at hA28
      refine runLineAndBranch (bodyLen - pos) nextPtr 1#64 nextLen (by omega)
        (fun entries' sc' F21 hExit21 hInv' => by
          dsimp only [blk21ArgsV4]
          rm_l2_steps
          wp_erased_split hdone
          · rw [hStepEq] at hInv'
            exact hExit21 50 _ _ (by simp [rvExecOut])
              (Or.inr ⟨by simp, rfl, rfl, _, entries', sc', hInv', by rw [hStepEq]⟩)
          · simp at hdone)
        a28 w0 F28 ⟨hA28, rfl⟩ hExit28
  exact hStep _ w0 F ⟨rfl, by rw [hRemLen]⟩ hExit

/-- Loop exit (`Block 50` → `Block 6` → `Block 7`): drops the final map and frees the stdin buffer. -/
private theorem rust_main_loop_exit_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta) {dqPanic : Dfrac}
    {origStdin outInit errInit : List (BitVec 8)}
    {consumedFin finalCap : Nat} {entriesFin : List Pure.BucketEntry}
    {mapFin : CliMap} {scFin : Bool} {outFin errFin : List (BitVec 8)} {finalPtr : BitVec 64}
    (hrs : ctx ⊢ rs.Ctx) (hab_invs : RustMainAllocaInvsV4 ab)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (hBnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hinv : CliLoopPureInv origStdin.length consumedFin entriesFin mapFin outFin scFin)
    (hout_eq : outFin = cliFinalOut origStdin) (herr_eq : errFin = cliFinalErr origStdin)
    (hexit_eq : cliExitByte origStdin = 0#8)
    (hptr_ne : finalPtr ≠ 0#64) (hcap_pos : 0 < finalCap)
    (hle_cap : origStdin.length ≤ finalCap) (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
        origStdin.length entriesFin mapFin scFin outInit outFin errInit errFin ∗
      ptsTo finalPtr .full origStdin ∗
      StdinBufFrame pl m ab dqPanic origStdin finalPtr finalCap) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
        tailPost (fun out _ => onExit out) 50 [.int .w64 (ab 0 + 128#64)] := by
  have hcap_ne0 : finalCap ≠ 0 := by omega
  dsimp only [RustMainLoopRes, StdinBufFrame]; simp only [hcap_ne0, ↓reduceIte]
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ u64MapOwn_open_hdrQ)) ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  refine sepExists_elim fun h => ?_
  refine Entails.trans (Q := ⌜Pure.SwissTableInv entriesFin h.growthLeft.toNat h.items.toNat ∧
    Pure.RefinesAssocMap entriesFin mapFin⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hst, href⟩ => ?_
  let sideF : SepProp :=
    ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
    ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
    ptsToUninit (rmBase ab + 56#64) 8 ∗
    (|==> ptsToUninit (rmBase ab + 64#64) 24) ∗
    (|==> ptsToUninit (ab 1) 8) ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m scFin (outInit ++ outFin) ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    stderrStream (errInit ++ errFin) ∗
    ptsToUninit (ab 0) 8 ∗
    ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
    ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
    ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
    ptsTo finalPtr .full origStdin ∗
    ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
    m.Block finalPtr finalCap ∗
    StdinInstanceReady pl m ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    stdinStream []
  rm_l2_enter; wp_erased_pure; rw [ab0_add_32]
  wp_erased_load; wp_erased_pure; wp_erased_load; wp_erased_pure; rw [ab0_128_neg20]
  refine wpOps_store_bupd_erased (A := arm64V4Arch) (a := rmBase ab + 88#64)
    (F := ptsToUninit ((rmBase ab + 88#64) + 16#64) 16 ∗ TableBackingOwn m.Block h entriesFin ∗
      ta.Pool (Pure.hashbrownNetBudget origStdin.length)
        (liveTableCost entriesFin) (liveTableCount entriesFin) scFin ∗ sideF)
    (hAddr := rfl)
    (hBupd := by
      refine Entails.trans (Q := (|==> ptsToUninit (rmBase ab + 88#64) 32) ∗ _) (by sep_perm) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      rw [ptsToUninit_split (rmBase ab + 88#64) 16 16 (by decide)]
      change _ ⊢ ptsToUninit (rmBase ab + 88#64) 16 ∗ _; dsimp only [sideF]; sep_perm) ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE]
  change (ptsTo (rmBase ab + 88#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗ _) ⊢ _
  wp_erased_steps
  have hdrop_ok := drop_ok_hdrQ ops 88 h entriesFin mapFin
    (Pure.hashbrownNetBudget origStdin.length) (liveTableCost entriesFin) scFin
    hab_invs.tmp_ne hab_invs.tmp_al8 hab_invs.tmp_bnd hst href
  have h88_16 : (rmBase ab + 88#64) + 16#64 = rmBase ab + BitVec.ofNat 64 (88 + 16) := by
    rw [BitVec.add_assoc]; rfl
  refine wpOps_call_abi0 (cc := aapcs64CallConv 1 0 0 0 false) (ctx := ctx) (sym := 19) (ccId := 3)
    (stackNeed := 64 + m.freeStackNeed) (sig := CallSig.c 1 0 (64 + m.freeStackNeed) .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 1 0 (64 + m.freeStackNeed) .sysv)
    (hOk := hdrop_ok) (hStack := Nat.le_refl _)
    (preP := ptsTo (rmBase ab + 88#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
      ptsTo ((rmBase ab + 88#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
      TableBackingOwn m.Block h entriesFin ∗
      ta.Pool (Pure.hashbrownNetBudget origStdin.length)
        (liveTableCost entriesFin) (liveTableCount entriesFin) scFin)
    (Q := ptsToUninit (rmBase ab + 88#64) 32 ∗
      ta.Pool (Pure.hashbrownNetBudget origStdin.length) 0 0 scFin)
    (F := sideF)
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
  · dsimp only [sideF]
    wp_erased_steps
    wp_erased_split hnz
    · have hsc_eq : scFin = cliFinalSc origStdin := by rw [hinv.sc_eq, hout_eq]; rfl
      refine Entails.trans ?_ (rust_main_dealloc_wp_v4 hrs hBnd0 hBnd1 (by rw [hexit_eq]; rfl)
        hptr_ne hle_cap hcap_max)
      have h96 :
          (ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
            ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
            ptsToUninit (rmBase ab + 56#64) 8 ∗
            (|==> ptsToUninit (rmBase ab + 64#64) 24) ∗
            ptsToUninit (rmBase ab + 88#64) 32) ⊢
          |==> ptsToUninit (rmBase ab + 24#64) 96 := by
        rw [split96_alloca0_loop (rmBase ab)]
        refine Entails.trans (Q :=
          (ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
            ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h))) ∗
          (|==> ptsToUninit (rmBase ab + 64#64) 24) ∗
          (ptsToUninit (rmBase ab + 56#64) 8 ∗ ptsToUninit (rmBase ab + 88#64) 32)) (by sep_perm) ?_
        exact Entails.trans (bupd_sepConj_both (hdrQ_to_uninit (rmBase ab + 24#64) _ _)
          (bupd_frame_r _ _)) (bupd_mono (by sep_perm))
      have hheap := pool_to_heap m ta (Pure.hashbrownNetBudget origStdin.length) (cliFinalSc origStdin)
      dsimp only [RustMainExitRes]; rw [hout_eq, herr_eq, hsc_eq]
      refine Entails.trans (Q :=
        (ptsTo (rmBase ab + 24#64) .full (leBytes128 (rawMapHdrQ0 h)) ∗
          ptsTo ((rmBase ab + 24#64) + 16#64) .full (leBytes128 (rawMapHdrQ1 h)) ∗
          ptsToUninit (rmBase ab + 56#64) 8 ∗
          (|==> ptsToUninit (rmBase ab + 64#64) 24) ∗
          ptsToUninit (rmBase ab + 88#64) 32) ∗
        ta.Pool (Pure.hashbrownNetBudget origStdin.length) 0 0 (cliFinalSc origStdin) ∗ _) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono h96 (sepConj_mono_left _ hheap)) (by sep_perm)
    · exfalso
      have hcap_ne0_bv : BitVec.ofNat 64 finalCap ≠ 0#64 := fun he => by
        have ht := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega)] at ht
        omega
      simp [hcap_ne0_bv] at hnz

/-! ## 2. Valid-Input (`Block 19`) & Post-Read (`Block 8` / `Block 9`) Drivers -/

/-- Valid-input driver (`Block 19` → `rust_main_cmd_loop_region` → `Block 50`). -/
private theorem rust_main_run_valid_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta) {dqPanic : Dfrac}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit bodyLen : Nat}
    {oldPtr finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvsV4 ab)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (hBnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal)
    (hne : origStdin ≠ []) (hbody_le : bodyLen ≤ origStdin.length)
    (hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen))
    (hany : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = false) :
    (StdinBufFrame pl m ab dqPanic origStdin finalPtr finalCap ∗
      ptsTo finalPtr .full origStdin ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗
      (|==> ptsToUninit (ab 1) 8) ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
        tailPost (fun out _ => onExit out) 19
        [.int .w64 (ab 0 + 128#64), .int .w64 finalPtr, .int .w64 (BitVec.ofNat 64 bodyLen)] := by
  have hlen_pos : 0 < origStdin.length := List.length_pos_iff.mpr hne
  have ⟨hle_cap, hcap_max, _, _, hcap_nz, hpf_lo, _, hsf_lo, _⟩ := hvec
  have hcap_pos : 0 < finalCap := by omega
  have ⟨_, hptr_ne, _, hva_lim⟩ := hcap_nz (by omega)
  have hOrigLt : finalPtr.toNat + origStdin.length < 2 ^ 64 := by
    dsimp only [USER_VA_LIMIT] at hva_lim; omega
  have hnb := hashbrownNetBudget_le hlen_max
  have hpa := ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).1
  have hsa := ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).1
  rm_l2_steps; rw [ab0_add_32]
  let sideF : SepProp :=
    ptsToUninit (rmBase ab + 56#64) 8 ∗ ptsToUninit (rmBase ab + 64#64) 24 ∗
    ptsToUninit (rmBase ab + 88#64) 32 ∗ ta.Pool (Pure.hashbrownNetBudget origStdin.length) 0 0 true
  have hnew_ok := abiCallOk_frame_bupd (ops.new_ok (rmBase ab + 24#64)) sideF sideF (bupd_intro _)
  refine wpOps_call_abi0 (cc := aapcs64Sret 0) (ctx := ctx) (sym := 4) (ccId := 5)
    (stackNeed := 0) (sig := aapcs64SretCallSig 0 0 .sysv)
    (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64Sret 0 0 .sysv)
    (hOk := hnew_ok) (hStack := Nat.le_refl _)
    (preP := (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗ ta.InitHeap 2 physFinal slotsFinal)
    (Q := U64MapOwn m.Block (rmBase ab + 24#64) [] [] ∗ sideF)
    (F := StdinBufFrame pl m ab dqPanic origStdin finalPtr finalCap ∗
      ptsTo finalPtr .full origStdin ∗ (|==> ptsToUninit (ab 1) 8) ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream errInit)
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    have hx8 : rb.x8 = rmBase ab + 24#64 := readArgs_sret0 hArgs
    dsimp only [hbNewSpec, sideF]
    refine Entails.trans (bupd_sepConj_both (Entails.refl _) (initHeap2_to_pool m ta hnb hpa hsa)) (bupd_mono ?_)
    rw [split96_alloca0_loop (rmBase ab)]
    refine Entails.trans (Q := ptsToUninit (rmBase ab + 24#64) 32 ∗ _) (by sep_perm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx8, hab_invs.map_ne, hab_invs.map_al8, hab_invs.map_bnd⟩ (Entails.refl _))
  · wp_erased_steps
    have h3_eq : BitVec.zeroExtend W.w64.bits 3#32 = 3#64 := rfl
    rw [rustMainEnvCtx_symAddr_5 _ _ _ _ hpl, rustMainEnvCtx_symAddr_6, rustMainEnvCtx_symAddr_7,
      ab0_128_sub_20, BitVec.zero_or, BitVec.zero_or, h3_eq]
    have hany_spec : ((splitLines origStdin).any (·.length > MaxLineLen)) = false := by
      rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany
    have heval_eq : Pure.evalCliLines (Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)) =
        evalLines (splitLines origStdin) := by
      rw [← hsplit_lines, pure_splitCliLines_eq, pure_evalCliLines_eq]
    let fin := (Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).foldl Pure.evalCliStep ([], [], [])
    have hLoop := rust_main_cmd_loop_region (onExit := onExit) (pl := pl) (ctx := ctx)
      (m := m) (ta := ta) (rs := rs)
      (tp := tp) (tid := tid) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
      (dqLse := dqLse) (lseFlag := lseFlag) (cfg := cfg) (ab := ab)
      (post := rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
      (tailPost := tailPost)
      ops finalPtr origStdin outInit errInit bodyLen
      (StdinBufFrame pl m ab dqPanic origStdin finalPtr finalCap) fin
      hpl_cli hpl_err hctx_cli hctx_err hrs hfwd hstdout_invs hab_invs
      hptr_ne hOrigLt hbody_le hlen_max
    have hRun := hLoop (blk22ArgsV4 pl ab finalPtr (BitVec.ofNat 64 bodyLen))
      ⟨stdinBufMem finalPtr origStdin,
        RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
          origStdin.length [] [] true outInit [] errInit [] ∗
          StdinBufFrame pl m ab dqPanic origStdin finalPtr finalCap⟩ emp
      ⟨0, 0, [], [], true, [], [], Nat.zero_le _, by omega,
        CliLoopPureInv_init origStdin.length, by simp [fin], by simp [blk22ArgsV4], rfl⟩
      (fun b args50 w50 _ ⟨hb, hA50, _, entriesFin, scFin, hInvFin, hW50⟩ => by
        subst hb; subst hA50; subst hW50
        refine Entails.trans ?_ (rust_main_loop_exit_wp_v4 ops hrs hab_invs hBnd0 hBnd1 hInvFin
          (by simp only [cliFinalOut, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
          (by simp only [cliFinalErr, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
          (by simp only [cliExitByte, hany_spec, Bool.false_eq_true, ↓reduceIte])
          hptr_ne hcap_pos hle_cap hcap_max)
        change (interpWorld (L := rmAtomIpm) sepPropState _ ∗ emp) ⊢ _
        rw [interpWorld_atom_eq, sepPropState_interp, interp_stdinBufMem_eq]
        dsimp only; sep_perm)
    refine Entails.trans ?_ hRun
    change _ ⊢ (interpWorld (L := rmAtomIpm) sepPropState _ ∗ emp)
    rw [interpWorld_atom_eq, sepPropState_interp, interp_stdinBufMem_eq]
    dsimp only [RustMainLoopRes, sideF]; rw [List.append_nil, List.append_nil]
    refine Entails.trans (Q := ptsToUninit (rmBase ab + 64#64) 24 ∗ ptsToUninit (rmBase ab + 88#64) 32 ∗ _)
      (by sep_perm) ?_
    exact Entails.trans (sepConj_mono (bupd_intro _) (sepConj_mono_left _ (bupd_intro _))) (by sep_perm)

/-- Post-read driver (`Block 8` → `Block 18` on empty stdin, or `Block 9` via `wpOps_load_bufByte`
    → `rust_main_prescan_loop_region` → `Block 19` / `Block 52`). -/
private theorem rust_main_post_read_wp_v4 [SepPersistent ctx]
    (ops : HashbrownMapOps onExit pl ctx m ta) {dqPanic : Dfrac}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvsV4 ab)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (hBnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps 1#64 finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal) :
    (StdinBufFrame pl m ab dqPanic origStdin finalPtr finalCap ∗
      ptsTo finalPtr .full origStdin ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗
      (|==> ptsToUninit (ab 1) 8) ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
        tailPost (fun out _ => onExit out) 8 [.int .w64 (ab 0 + 128#64)] := by
  dsimp only [StdinBufFrame]
  rm_l2_enter; wp_erased_pure; rw [ab0_add_24]; wp_erased_steps
  wp_erased_split hempty
  · have hlen0 : origStdin.length = 0 := by
      have heq : BitVec.ofNat 64 origStdin.length = 0#64 := beq_iff_eq.mp hempty
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega)] at ht
      exact ht
    rcases List.eq_nil_of_length_eq_zero hlen0 with rfl
    rm_l2_steps
    have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
    have hsplit_nil : splitLines [] = [] := by rw [← pure_splitCliLines_eq]; rfl
    have hout_nil : cliFinalOut [] = [] := by simp [cliFinalOut, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have herr_nil : cliFinalErr [] = [] := by simp [cliFinalErr, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have hsc_nil : cliFinalSc [] = true := by simp [cliFinalSc, hout_nil]
    have hexit_nil : cliExitByte [] = 0#8 := by simp [cliExitByte, hsplit_nil]
    refine Entails.trans ?_ (rust_main_epilogue_wp_v4 hrs hBnd0 hBnd1 (by rw [hexit_nil]; rfl) hvec)
    have hheap : ta.InitHeap 2 physFinal slotsFinal ⊢ |==> m.Heap (Pure.hashbrownNetBudget 0) 64 :=
      Entails.trans (initHeap_to_heap m ta (k := 2)
        ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).2
        ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).2) (bupd_intro _)
    dsimp only [RustMainExitRes]; rw [hout_nil, herr_nil, hsc_nil, List.append_nil, List.append_nil]
    refine Entails.trans (Q := ta.InitHeap 2 physFinal slotsFinal ∗ _) (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_left _ hheap) (by sep_perm)
  · have hlen_pos : 0 < origStdin.length :=
      Classical.byContradiction fun hle0 => by
        have hz : origStdin.length = 0 := by omega
        rw [hz] at hempty; simp at hempty
    have hne : origStdin ≠ [] := List.length_pos_iff.mp hlen_pos
    have hlt_last : origStdin.length - 1 < origStdin.length := Nat.sub_lt hlen_pos (by decide)
    let bodyLen := if origStdin[origStdin.length - 1]'hlt_last == 0x0a#8 then origStdin.length - 1 else origStdin.length
    have hbody_le : bodyLen ≤ origStdin.length := by dsimp only [bodyLen]; split <;> omega
    have hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen) :=
      splitCliLines_of_nonempty hne
    have hlt64 : origStdin.length < 2 ^ 64 := by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega
    have hbnd_orig : finalPtr.toNat + origStdin.length ≤ 2 ^ 64 := by
      have := hvec.1; have := hvec.2.2.1; omega
    have hsub1 : BitVec.ofNat 64 origStdin.length - 1#64 = BitVec.ofNat 64 (origStdin.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega))]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
        Nat.mod_eq_of_lt (show origStdin.length - 1 < 2 ^ 64 by omega)]
    rm_l2_enter; wp_erased_pure; rw [ab0_add_16]; wp_erased_load; wp_erased_pure
    let uPre : SepProp :=
      StdinBufFrame pl m ab dqPanic origStdin finalPtr finalCap ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗ (|==> ptsToUninit (ab 1) 8) ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream errInit ∗ ta.InitHeap 2 physFinal slotsFinal
    let wPre : WorldState SepProp := ⟨stdinBufMem finalPtr origStdin, uPre⟩
    refine Entails.trans (Q := interpWorld (L := rmAtomIpm) sepPropState wPre ∗ emp)
      (by rw [interpWorld_atom_eq, sepPropState_interp, interp_stdinBufMem_eq]
          dsimp only [wPre, uPre, StdinBufFrame]; sep_perm) ?_
    refine wpOps_load_bufByte (base := finalPtr) (bs := origStdin) (u := uPre) (F := emp)
      (off := origStdin.length - 1) hbnd_orig hlt_last (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
        rw [hsub1]) ?_
    wp_erased_steps
    have hbody_bv :
        (if ((BitVec.zeroExtend 32 (origStdin[origStdin.length - 1]'hlt_last)) == 10#32) = true
          then BitVec.ofNat 64 origStdin.length - 1#64
          else BitVec.ofNat 64 origStdin.length) = BitVec.ofNat 64 bodyLen := by
      rw [hsub1]; dsimp only [bodyLen]
      by_cases hnl : origStdin[origStdin.length - 1]'hlt_last = 0x0a#8
      · simp [hnl]
      · have h32 : (BitVec.zeroExtend 32 (origStdin[origStdin.length - 1]'hlt_last) == 10#32) = false :=
          beq_eq_false_iff_ne.mpr fun heq => hnl (by bv_omega)
        have h8 : (origStdin[origStdin.length - 1]'hlt_last == 0x0a#8) = false :=
          beq_eq_false_iff_ne.mpr hnl
        simp [h32, h8]
    have h0_eq : BitVec.zeroExtend W.w64.bits (0#32 ||| 0#32) = 0#64 := rfl
    rw [hbody_bv, h0_eq]
    have hPreLift := rust_main_prescan_loop_region (onExit := onExit)
      (envCtx := rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs))
      (cfg := cfg) (ab := ab)
      (post := rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
      (tailPost := tailPost)
      wPre finalPtr origStdin bodyLen rfl hbnd_orig hbody_le hlt64
    refine hPreLift _ wPre emp ⟨rfl, 0, Nat.zero_le _, by simp [blk12ArgsV4], by simp⟩ ?_
    intro b argsOut wOut _ ⟨hWOut, hCases⟩
    subst hWOut
    change (interpWorld (L := rmAtomIpm) sepPropState wPre ∗ emp) ⊢ _
    rw [interpWorld_atom_eq, sepPropState_interp, interp_stdinBufMem_eq]
    dsimp only [wPre, uPre]
    rcases hCases with ⟨rfl, rfl, hany_f⟩ | ⟨rfl, rfl, hany_t⟩
    · exact Entails.trans (by sep_perm) (rust_main_run_valid_wp_v4 ops hpl hpl_cli hpl_err
        hctx_cli hctx_err hrs hfwd hstdout_invs hab_invs hBnd0 hBnd1 hlen_max hphys_init hslots_init
        hphys1 hslots1 hvec hne hbody_le hsplit_lines hany_f)
    · dsimp only [StdinBufFrame]
      exact Entails.trans (by sep_perm) (rust_main_line_too_long_wp_v4 hpl hpl_err hro_long
        hctx_err hrs hstdout_invs hab_invs hBnd0 hBnd1 hphys_init hslots_init hphys1 hslots1 hvec
        (by rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany_t))

end Drivers

/-! ## 3. Top-Level `rust_main_atom_ok` & `@[fn_spec] rust_main_sym_ok` -/

private theorem rust_main_veneers_ok {pl : LinkPlacement} {ctx : SepProp}
    (hpl : RustMainPlacement pl) :
    ctx ⊢ AtomVeneersLoaded rustMainAtom pl := by
  refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
  change r ∈ rNvCsgSBH4q8JdHO_13hashbrown_cli4mainAtom.relocs at hr
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  have hlen : rNvCsgSBH4q8JdHO_13hashbrown_cli4mainAtom.relocs.length = 34 := by decide
  rw [hlen] at hi
  rcases (by omega :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
    i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
    i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
    i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpl.ven_rm_stdin
  · exact hpl.ven_rm_read_to_end
  · exact hpl.ven_rm_drop_err1
  · exact hpl.ven_rm_dealloc
  · exact hpl.ven_rm_new
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · exact hpl.ven_rm_remove
  · exact hpl.ven_rm_parse_cmd
  · exact hpl.ven_rm_is_empty
  · exact hpl.ven_rm_print_bool1
  · exact hpl.ven_rm_err_inv
  · exact hpl.ven_rm_drop_err2
  · exact hpl.ven_rm_get
  · exact hpl.ven_rm_contains
  · exact hpl.ven_rm_print_bool2
  · exact hpl.ven_rm_len
  · exact hpl.ven_rm_print_u64
  · exact hpl.ven_rm_insert
  · exact hpl.ven_rm_clear
  · exact hpl.ven_rm_drop_wc
  · exact hpl.ven_rm_with_cap
  · exact hpl.ven_rm_print_none
  · exact hpl.ven_rm_drop_exit
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · rcases hkind with h | h <;> cases h
  · exact hpl.ven_rm_err_long
  · exact hpl.ven_rm_drop_err3

public theorem rust_main_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.atomAddr rustMainAtom.id) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  have hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_cli : ctx ⊢ CliHelpersCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_err : ctx ⊢ StderrCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl := Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
  have hven : ctx ⊢ AtomVeneersLoaded rustMainAtom pl := rust_main_veneers_ok hpl
  let ioFrame : SepProp :=
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    StdoutCliOwn pl m true outInit ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream errInit
  let initUser (ab : AllocaId → BitVec 64) : SepProp :=
    ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
    stdinStream origStdin ∗ ta.InitHeap 0 physInit slotsInit ∗ ioFrame
  refine abiCallOk_of_regionLiftTerm_noTpidrWith (U := SepProp) (stSpec := sepPropState)
    (rv := { entry := 0, bodyBlocks := [], exits := [] })
    (pre := fun _ ab args w =>
      args = [] ∧ stdinInstanceAddr pl ≠ 0#64 ∧ StdoutCliInvs pl tp tid ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧ hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit ∧ (ab 0).toNat + 128 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64 ∧
      w = ⟨emptyMemState, initUser ab⟩)
    (exitPost := fun _ _ _ => False)
    (hEntry := rfl) (hExits := rfl) (hStack := Nat.le_refl _)
    (hLower := rustMainLower m ta rs hcode hven)
    (hPre := fun rb ab _ => by
      have hAllocs : allocaRes cliRustMain_l2.allocas ab =
          (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗
           ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := rfl
      rw [hAllocs]
      dsimp only [rustMainSpec, readCallConvArgs, cliRustMain_cc, Arm64Loc.readMachineRegs]
      refine Entails.trans (Q := ⌜stdinInstanceAddr pl ≠ 0#64 ∧ StdoutCliInvs pl tp tid ∧
        origStdin.length ≤ HashbrownCliMaxStdin ∧ hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
        hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
        ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hstdin_ne, hstdout_invs, hlen_max, hphys_init, hslots_init⟩ => ?_
      refine pure_sepConj_elim_left fun hBnd0 => pure_sepConj_elim_left fun hBnd1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ ⟨emptyMemState, initUser ab⟩)
      refine pure_sepConj_intro_left ⟨rfl, hstdin_ne, hstdout_invs, hlen_max, hphys_init, hslots_init,
        hBnd0, hBnd1, rfl⟩ ?_
      rw [interpWorld_atom_eq, sepPropState_interp, interp_emptyMemState]
      dsimp only [initUser, ioFrame, StdoutCliEnv]; sep_perm)
    (hLift := fun rb ab hLay => by
      intro args w F ⟨hArgs, hstdin_ne, hstdout_invs, hlen_max, hphys_init, hslots_init,
        hBnd0, hBnd1, hW⟩ _
      subst hArgs; subst hW
      have hab_invs := rustMainAllocaInvsV4_of_layout hLay hBnd0
      change (interpWorld (L := rmAtomIpm) sepPropState _ ∗ F) ⊢ _
      rw [interpWorld_atom_eq, sepPropState_interp, interp_emptyMemState]; dsimp only [initUser]
      refine Entails.trans (Q := ptsToUninit (ab 0) 128 ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (ptsToUninit_split_8_120 (ab 0))) ?_
      refine Entails.trans (Q := ptsToUninit (rmBase ab) 120 ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (split120_entry_entails (rmBase ab))) ?_
      rw [ptsToUninit_split (rmBase ab) 8 8 (by decide)]
      rm_l2_enter; wp_erased_pure; rw [ab0_add_24]; wp_erased_store; wp_erased_steps
      have hs1_ok := AbiCallOk.mono_ctx hta_stdin (ta.stdin_first_init_ok dqLse lseFlag physInit slotsInit)
      refine wpOps_call_abi1 (cc := aapcs64CallConv 0 1 0 0 false) (ctx := ctx) (sym := 0) (ccId := 1)
        (stackNeed := 192 + ta.allocStackNeed)
        (sig := CallSig.c 0 1 (192 + ta.allocStackNeed) .sysv)
        (hRetLocs := rfl) (hSig := callConvToCallSig?_aapcs64C 0 1 (192 + ta.allocStackNeed) .sysv)
        (hOk := hs1_ok) (hStack := Nat.le_refl _)
        (preP := RWDataAtomInit stdinInstanceAtom pl ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ta.InitHeap 0 physInit slotsInit)
        (Q := fun r0 => ⌜r0 = stdinInstanceAddr pl⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdinInstanceReady pl m ∗
          ta.InitHeap 1 (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
            (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP))
        (F := ptsToU64 (rmBase ab) .full 0#64 ∗ ptsToU64 (rmBase ab + 8#64) .full 1#64 ∗
          ptsToU64 (rmBase ab + 16#64) .full 0#64 ∗ ptsToUninit (rmBase ab + 24#64) 8 ∗
          ptsToUninit (rmBase ab + 32#64) 88 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 8 ∗
          ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
          stdinStream origStdin ∗ ioFrame ∗ F)
        ?_ ?_ ?_ (fun _ _ => by dsimp only [RustStd.stdinFirstPoolInitSpec]; sep_perm) ?_
      · intro _ h
        simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase, BitVec.add_zero] using h
      · dsimp only [ptsToU64, Val.encodeLE]; sep_perm
      · intro _ _
        dsimp only [RustStd.stdinFirstPoolInitSpec]
        exact Entails.trans (pure_sepConj_intro_left ⟨hstdin_ne,
          (phys_need_all (phys1 := 0) (fin := 0) hphys_init).1,
          (slots_need_all (slots1 := 0) (fin := 0) hslots_init).1⟩ (by sep_perm)) (bupd_intro _)
      · intro r0_s1
        refine Entails.trans (Q := ⌜r0_s1 = stdinInstanceAddr pl⌝ ∗ _) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hx0_s1 => ?_; subst hx0_s1
        wp_erased_pure; rw [ab0_add_32]; wp_erased_store; wp_erased_pure; rw [ab0_add_32]
        have hs2_ok := AbiCallOk.mono_ctx hta_stdin
          (ta.stdin_read_init_ok (rmBase ab + 24#64) (rmBase ab) 1#64 .full dqLse dqPanic lseFlag
            origStdin (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
            (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP))
        refine wpOps_call_abi2 (cc := aapcs64CallConv 2 2 0 0 false) (ctx := ctx) (sym := 1) (ccId := 2)
          (stackNeed := 336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed)
          (sig := CallSig.c 2 2 (336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed) .sysv)
          (hRetLocs := rfl)
          (hSig := callConvToCallSig?_aapcs64C 2 2
            (336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed) .sysv)
          (hOk := hs2_ok) (hStack := Nat.le_refl _)
          (preP := ptsToU64 (rmBase ab + 24#64) .full (stdinInstanceAddr pl) ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
            StdinInstanceReady pl m ∗ ptsToU64 (rmBase ab) .full 0#64 ∗
            ptsToU64 (rmBase ab + 8#64) .full 1#64 ∗ ptsToU64 (rmBase ab + 16#64) .full 0#64 ∗
            stdinStream origStdin ∗
            ta.InitHeap 1 (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
              (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP))
          (Q := fun r0 r1 =>
            ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
              ⌜r0 = 0#64 ∧ r1 = BitVec.ofNat 64 origStdin.length ∧
                HashbrownStdinVecResultProps 1#64 finalPtr origStdin
                  (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
                  (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
                  finalCap physFinal slotsFinal⌝ ∗
              ptsToU64 (rmBase ab + 24#64) .full (stdinInstanceAddr pl) ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
              ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
              StdinInstanceReady pl m ∗ ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
              ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
              ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
              ptsTo finalPtr .full origStdin ∗
              ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
              (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
              stdinStream [] ∗ ta.InitHeap 2 physFinal slotsFinal)
          (F := ptsToUninit (rmBase ab + 32#64) 88 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 8 ∗ ioFrame ∗ F)
          ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
        · intro _ h
          simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase, BitVec.add_zero] using h
        · dsimp only [ptsToU64, Val.encodeLE]; sep_perm
        · intro rb' hArgs'
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hArgs'
          rcases readArgs_c2 (Or.inr (Or.inr hArgs')) with ⟨hx0, hx1⟩
          dsimp only [stdinReadPoolInitSpec]
          exact Entails.trans (pure_sepConj_intro_left ⟨hx0, hx1, hab_invs.vec_bnd, hlen_max,
            (phys_need_all (phys1 := 0) (fin := 0) hphys_init).2.1,
            (slots_need_all (slots1 := 0) (fin := 0) hslots_init).2.1⟩ (by sep_perm)) (bupd_intro _)
        · intro r0_s2 r1_s2
          rw [sepExists_sepConj_left]; refine sepExists_elim fun finalCap => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun finalPtr => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun physFinal => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun slotsFinal => ?_
          refine Entails.trans (Q := ⌜r0_s2 = 0#64 ∧ r1_s2 = BitVec.ofNat 64 origStdin.length ∧
            HashbrownStdinVecResultProps 1#64 finalPtr origStdin
              (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
              (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
              finalCap physFinal slotsFinal⌝ ∗ _) (by sep_perm) ?_
          refine pure_sepConj_elim_left fun ⟨hx0_s2, _, hvec⟩ => ?_; subst hx0_s2
          wp_erased_steps
          wp_erased_split hok
          · refine Entails.trans ?_ (rust_main_post_read_wp_v4 ops hpl hpl_cli hpl_err hro_long
              hctx_cli hctx_err hrs hfwd hstdout_invs hab_invs hBnd0 hBnd1 hlen_max hphys_init
              hslots_init rfl rfl hvec)
            have h96 :
                (ptsToU64 (rmBase ab + 24#64) .full (stdinInstanceAddr pl) ∗
                  ptsToUninit (rmBase ab + 32#64) 88) ⊢ |==> ptsToUninit (rmBase ab + 24#64) 96 := by
              rw [split96_alloca0_head8 (rmBase ab)]
              exact Entails.trans (sepConj_mono_left _ (rm_ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)
            dsimp only [StdinBufFrame, ioFrame, StdoutCliEnv]
            refine Entails.trans (Q :=
              (ptsToU64 (rmBase ab + 24#64) .full (stdinInstanceAddr pl) ∗
                ptsToUninit (rmBase ab + 32#64) 88) ∗ ptsToUninit (ab 1) 8 ∗ F ∗ _) (by sep_perm) ?_
            exact Entails.trans (sepConj_mono h96
              (sepConj_mono (bupd_intro _) (sepConj_mono_left _ (affine_elim F)))) (by sep_perm)
          · simp at hok)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli4main"]
public theorem rust_main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.symAddr rustMainSym) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  rw [hpl.sym_rust_main]
  exact rust_main_atom_ok m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit hpl hpl_cli hpl_err hctx hta_stdin hrs hfwd

end CaseStudies.Hashbrown.Proofs.V4
