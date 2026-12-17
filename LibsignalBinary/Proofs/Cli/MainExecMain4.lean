/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain3 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecParse6
import LibsignalBinary.Proofs.Cli.MainExecParse
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2

/-!
# `libsignal-cli` `main` `run` + `Stores::commit` + `stdout` & Top-Level `AbiCallOk` (`Cli.MainExecMain4`)

Completes `mainAtom + 0x7ac .. +0xba4` (`libsignal_cli::run` dispatch, `Stores` + `out` stack
shuffle, `Stores::commit`, `write_stdout`, and `Rejected` error cleanup) and combines `MainExecParse`,
`MainExecParse6`, and `MainExecMain3` to establish `cli_exec_main_ok` and
`cli_exec_main_malformed_ok` on `pl.symAddr cliMainSym` (`mainAtom`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain4

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved Reaches cStringOfBytes emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append regsOwn fdCredit fsEntries stdinStream stdoutStream
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro bupd_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (stdioOpenTok openatCap)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvShapeOk ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliCallVal CliCallOwn DirOwn StoresState StoresOwn CliRunResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval cliRunSpec cliRunSpec_frameX16 cliRunSpec_frameX30 cliRunAtom
  cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf readSavedFrame reaches_bupd_focus readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes CommitStoresValid commitStoresEntries
  COMMIT_PHYS COMMIT_SLOTS MAIN_MALFORMED_PHYS MAIN_MALFORMED_SLOTS mainValidPhys mainValidSlots mainStackNeed
  MainCalleeDeps MainSimdPreserved mainSimdPreserved_trans mainSimdPreserved_of_cs DirHeapOwn dirHdrBytes dirOwn_to_hdrBytes dirOwn_of_hdrBytes)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn MainCstrBufOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn rustVecU8Own_to_vecHeapOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse6 (main_parse_malformed_ok)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv)
open LibsignalBinary.Proofs.Cli.MainExecParse (main_parse_valid_ok)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (main_stores_commit main_post_commit_stdout_ok)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (MAX_SEND_PLAINTEXT reaches_perm ofNat_add_one_ne_zero main_run_err_at_b28)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (spF_off_props)
open LibsignalBinary.Proofs.Cli.MainExecMain3 (validEffInput validWithinStdinCap validIsSend main_post_parse_to_7ac)
open LibsignalBinary.Generated.Cli (mainAtom cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] cliRunSpec_frameX16 cliRunSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Context Lifting, `RustVecU8Buf` Slice Borrowing, & `StoresOwn` SIMD Byte Image -/

@[expose] def cliMainSym : String := "main"

private theorem msp_inspect {rb0 a b : MachineRegs} (h : MainSimdPreserved rb0 a) (hs : b.simd = a.simd) : MainSimdPreserved rb0 b := by
  unfold MainSimdPreserved at h ⊢; rwa [hs]
private theorem msp_eq {rb0 a b : MachineRegs} (h : MainSimdPreserved rb0 a)
    (v8 : b.simd.v8 = a.simd.v8) (v9 : b.simd.v9 = a.simd.v9) (v10 : b.simd.v10 = a.simd.v10) (v11 : b.simd.v11 = a.simd.v11)
    (v12 : b.simd.v12 = a.simd.v12) (v13 : b.simd.v13 = a.simd.v13) (v14 : b.simd.v14 = a.simd.v14) (v15 : b.simd.v15 = a.simd.v15) :
    MainSimdPreserved rb0 b :=
  mainSimdPreserved_trans h ⟨congrArg _ v8, congrArg _ v9, congrArg _ v10, congrArg _ v11, congrArg _ v12, congrArg _ v13, congrArg _ v14, congrArg _ v15⟩

theorem mainCalleeDeps_mono_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx ctx' : SepProp} [SepPersistent ctx] [SepPersistent ctx'] {m : MallocngIface onExit pl} {rd re rp rs rstk abortEnv}
    (h : ctx' ⊢ ctx) (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    MainCalleeDeps onExit pl ctx' m rd re rp rs rstk abortEnv :=
  { placement := deps.placement, loadedCtx := Entails.trans h deps.loadedCtx,
    mainCode := Entails.trans h deps.mainCode, runtime := deps.runtime,
    runtimeCtx := Entails.trans h deps.runtimeCtx, mallocCtx := Entails.trans h deps.mallocCtx,
    address_ok := fun sr sp dq bs pa sa => AbiCallOk.mono_ctx h (deps.address_ok sr sp dq bs pa sa),
    run_ok := fun sr cp sp ip np di df dt ent c st inp tp pa sa => AbiCallOk.mono_ctx h (deps.run_ok sr cp sp ip np di df dt ent c st inp tp pa sa) }

private def RustVecU8BufTail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then ⌜bs = [] ∧ ptr ≠ 0#64⌝
  else ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private theorem rustVecU8Buf_open_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗ ptsTo ptr .full bs ∗ RustVecU8BufTail block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; refine AtomSep.pure_elim fun ⟨hbs, hnz⟩ => ?_; subst hbs
    exact pure_sepConj_intro_left ⟨by have := ptr.isLt; simp; omega, Nat.zero_le _⟩ (by rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact AtomSep.pure_intro ⟨rfl, hnz⟩)
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hal, hva, hbnd⟩
    refine pure_sepConj_intro_left ⟨by omega, hle⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hc63, hnz, hal, hva, hbnd⟩ Entails.rfl)); sep_cancel

private theorem rustVecU8Buf_close_ptsTo (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo ptr .full bs ∗ RustVecU8BufTail block cap ptr bs) ⊢ RustVecU8Buf block cap ptr bs := by
  unfold RustVecU8Buf RustVecU8BufTail; by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; rw [AtomSep.sepConj_comm]; apply pure_sepConj_elim_left; intro ⟨hbs, hnz⟩
    subst hbs; rw [AtomSep.ptsTo_nil]; exact AtomSep.pure_intro ⟨rfl, hnz⟩
  · simp only [hc, ↓reduceIte]; rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left hp (by sep_perm)

private def dirSimdBytes (q0 q1 : BitVec 128) (w4 : BitVec 64) : List (BitVec 8) :=
  leBytes128 q0 ++ leBytes128 q1 ++ leBytes64 w4

@[simp] private theorem dirSimdBytes_length (q0 q1 : BitVec 128) (w4 : BitVec 64) : (dirSimdBytes q0 q1 w4).length = 40 := rfl

private theorem dirHdrBytes_eq_simd (cap : Nat) (bufPtr : BitVec 64) (len : Nat) (pathPtr : BitVec 64) (pathLen : Nat) :
    dirHdrBytes cap bufPtr len pathPtr pathLen =
      dirSimdBytes (bufPtr ++ BitVec.ofNat 64 cap) (pathPtr ++ BitVec.ofNat 64 len) (BitVec.ofNat 64 pathLen) := by
  unfold dirHdrBytes dirSimdBytes; rw [AtomSep.Pure.leBytes128_append, AtomSep.Pure.leBytes128_append]; simp only [List.append_assoc]

private def storesSimdBytes (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : List (BitVec 8) :=
  dirSimdBytes a0 b0 c0 ++ dirSimdBytes a1 b1 c1 ++ dirSimdBytes a2 b2 c2 ++ dirSimdBytes a3 b3 c3 ++
  dirSimdBytes a4 b4 c4 ++ dirSimdBytes a5 b5 c5 ++ dirSimdBytes a6 b6 c6 ++ dirSimdBytes a7 b7 c7

@[simp] private theorem storesSimdBytes_length (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).length = 320 := by simp [storesSimdBytes]

private def StoresRelocInv (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (st : StoresState) (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128) (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : SepProp :=
  ∃ₛ (c1' c2' c3' c4' c5' c6' c7' : Nat) (p1 p2 p3 p4 p5 p6 p7 : BitVec 64),
    ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0 ∧ b0 = (1#64 : BitVec 64) ++ BitVec.ofNat 64 st.identityOwn.length ∧ c0 = 0#64 ∧
      a1 = p1 ++ BitVec.ofNat 64 c1' ∧ b1 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id ++ BitVec.ofNat 64 st.identityPeers.length ∧ c1 = 10#64 ∧
      a2 = p2 ++ BitVec.ofNat 64 c2' ∧ b2 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id ++ BitVec.ofNat 64 st.signed.length ∧ c2 = 15#64 ∧
      a3 = p3 ++ BitVec.ofNat 64 c3' ∧ b3 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id ++ BitVec.ofNat 64 st.kyberOneTime.length ∧ c3 = 23#64 ∧
      a4 = p4 ++ BitVec.ofNat 64 c4' ∧ b4 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id ++ BitVec.ofNat 64 st.kyberLastResort.length ∧ c4 = 26#64 ∧
      a5 = p5 ++ BitVec.ofNat 64 c5' ∧ b5 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id ++ BitVec.ofNat 64 st.oneTime.length ∧ c5 = 17#64 ∧
      a6 = p6 ++ BitVec.ofNat 64 c6' ∧ b6 = pl.atomAddr cst8Atom.id ++ BitVec.ofNat 64 st.sessions.length ∧ c6 = 8#64 ∧
      a7 = p7 ++ BitVec.ofNat 64 c7' ∧ b7 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id ++ BitVec.ofNat 64 st.pubDir.length ∧ c7 = 6#64⌝ ∗
    DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗
    DirHeapOwn block c2' p2 st.signed ∗ DirHeapOwn block c3' p3 st.kyberOneTime ∗
    DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
    DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir

private theorem join_8x40_ptsTo (ptr : BitVec 64) {s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 8)}
    (h0 : s0.length = 40) (h1 : s1.length = 40) (h2 : s2.length = 40) (h3 : s3.length = 40)
    (h4 : s4.length = 40) (h5 : s5.length = 40) (h6 : s6.length = 40) (h7 : s7.length = 40) :
    (ptsTo ptr .full s0 ∗ ptsTo (ptr + 40#64) .full s1 ∗ ptsTo (ptr + 80#64) .full s2 ∗ ptsTo (ptr + 120#64) .full s3 ∗
      ptsTo (ptr + 160#64) .full s4 ∗ ptsTo (ptr + 200#64) .full s5 ∗ ptsTo (ptr + 240#64) .full s6 ∗ ptsTo (ptr + 280#64) .full s7) =
    ptsTo ptr .full (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) := by
  have l0 : BitVec.ofNat 64 s0.length = 40#64 := by rw [h0]
  have l1 : BitVec.ofNat 64 (s0 ++ s1).length = 80#64 := by simp [h0, h1]
  have l2 : BitVec.ofNat 64 (s0 ++ s1 ++ s2).length = 120#64 := by simp [h0, h1, h2]
  have l3 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3).length = 160#64 := by simp [h0, h1, h2, h3]
  have l4 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 200#64 := by simp [h0, h1, h2, h3, h4]
  have l5 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = 240#64 := by simp [h0, h1, h2, h3, h4, h5]
  have l6 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length = 280#64 := by simp [h0, h1, h2, h3, h4, h5, h6]
  rw [ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6, h7]), ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4, h5]), ptsTo_append (by simp [h0, h1, h2, h3, h4]),
      ptsTo_append (by simp [h0, h1, h2, h3]), ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h0, h1]),
      l0, l1, l2, l3, l4, l5, l6]; simp only [AtomSep.sepConj_assoc]

private theorem exI {α : Type} {L : SepProp} {P : α → SepProp} {x : α} (h : L ⊢ P x) : L ⊢ ∃ₛ y, P y := Entails.trans h (sepExists_intro P x)

set_option maxHeartbeats 400000 in
private theorem storesOwn_to_simdBytes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (st : StoresState) :
    StoresOwn pl block ptr .full st ⊢
      ∃ₛ (cap0 : Nat) (buf0 : BitVec 64) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128) (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64),
        ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0⌝ ∗
        ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
        StoresRelocInv pl block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold StoresOwn; apply pure_sepConj_elim_left; intro _hp320
  refine Entails.trans (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
      (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
        (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (dirOwn_to_hdrBytes block _ _ _ _)))))))) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro c7'; apply sepExists_elim; intro p7; apply sepExists_elim; intro c6'; apply sepExists_elim; intro p6
  apply sepExists_elim; intro c5'; apply sepExists_elim; intro p5; apply sepExists_elim; intro c4'; apply sepExists_elim; intro p4
  apply sepExists_elim; intro c3'; apply sepExists_elim; intro p3; apply sepExists_elim; intro c2'; apply sepExists_elim; intro p2
  apply sepExists_elim; intro c1'; apply sepExists_elim; intro p1; apply sepExists_elim; intro cap0; apply sepExists_elim; intro buf0
  have hc0_pure : DirHeapOwn block cap0 buf0 st.identityOwn ⊢ ⌜cap0 < 2 ^ 63⌝ ∗ DirHeapOwn block cap0 buf0 st.identityOwn := by
    unfold DirHeapOwn; apply pure_sepConj_elim_left; intro hp; exact pure_sepConj_intro_left hp.2.1 (pure_sepConj_intro_left hp Entails.rfl)
  refine Entails.trans (Q := DirHeapOwn block cap0 buf0 st.identityOwn ∗ ((ptsTo ptr .full (dirHdrBytes cap0 buf0 st.identityOwn.length 1#64 0) ∗
      ptsTo (ptr + 40#64) .full (dirHdrBytes c1' p1 st.identityPeers.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10) ∗
      ptsTo (ptr + 80#64) .full (dirHdrBytes c2' p2 st.signed.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15) ∗
      ptsTo (ptr + 120#64) .full (dirHdrBytes c3' p3 st.kyberOneTime.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23) ∗
      ptsTo (ptr + 160#64) .full (dirHdrBytes c4' p4 st.kyberLastResort.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26) ∗
      ptsTo (ptr + 200#64) .full (dirHdrBytes c5' p5 st.oneTime.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17) ∗
      ptsTo (ptr + 240#64) .full (dirHdrBytes c6' p6 st.sessions.length (pl.atomAddr cst8Atom.id) 8) ∗
      ptsTo (ptr + 280#64) .full (dirHdrBytes c7' p7 st.pubDir.length (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6)) ∗
     (DirHeapOwn block c1' p1 st.identityPeers ∗ DirHeapOwn block c2' p2 st.signed ∗
      DirHeapOwn block c3' p3 st.kyberOneTime ∗ DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
      DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir)))
    (by sep_cancel) (Entails.trans (sepConj_mono_left _ hc0_pure) ?_)
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap0
  refine Entails.trans (Q := (ptsTo ptr .full _ ∗ ptsTo (ptr + 40#64) .full _ ∗ ptsTo (ptr + 80#64) .full _ ∗ ptsTo (ptr + 120#64) .full _ ∗
      ptsTo (ptr + 160#64) .full _ ∗ ptsTo (ptr + 200#64) .full _ ∗ ptsTo (ptr + 240#64) .full _ ∗ ptsTo (ptr + 280#64) .full _) ∗
     (DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗ DirHeapOwn block c2' p2 st.signed ∗
      DirHeapOwn block c3' p3 st.kyberOneTime ∗ DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
      DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir)) (by sep_cancel) ?_
  simp only [dirHdrBytes_eq_simd]; rw [join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]
  apply exI (x := cap0); apply exI (x := buf0); iterate 24 apply exI
  refine pure_sepConj_intro_left ⟨hcap0, rfl⟩ ?_; unfold storesSimdBytes StoresRelocInv; refine sepConj_mono_right _ ?_
  apply exI (x := c1'); apply exI (x := c2'); apply exI (x := c3'); apply exI (x := c4'); apply exI (x := c5'); apply exI (x := c6'); apply exI (x := c7')
  apply exI (x := p1); apply exI (x := p2); apply exI (x := p3); apply exI (x := p4); apply exI (x := p5); apply exI (x := p6); apply exI (x := p7)
  exact pure_sepConj_intro_left ⟨hcap0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl

set_option maxHeartbeats 400000 in
private theorem storesOwn_of_simdBytes (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} (hp320 : ptr.toNat + 320 ≤ 2 ^ 64) (st : StoresState) (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128) (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
      StoresRelocInv pl block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ⊢ StoresOwn pl block ptr .full st := by
  unfold StoresRelocInv storesSimdBytes; simp only [AtomSep.sepExists_sepConj_right]
  iterate 14 (apply sepExists_elim; intro)
  rename_i c1' c2' c3' c4' c5' c6' c7' p1 p2 p3 p4 p5 p6 p7
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [← dirHdrBytes_eq_simd]; rw [← join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]; unfold StoresOwn; refine pure_sepConj_intro_left hp320 ?_
  refine Entails.trans (Q := (ptsTo ptr .full _ ∗ DirHeapOwn block cap0 buf0 st.identityOwn) ∗
    (ptsTo (ptr + 40#64) .full _ ∗ DirHeapOwn block c1' p1 st.identityPeers) ∗ (ptsTo (ptr + 80#64) .full _ ∗ DirHeapOwn block c2' p2 st.signed) ∗
    (ptsTo (ptr + 120#64) .full _ ∗ DirHeapOwn block c3' p3 st.kyberOneTime) ∗ (ptsTo (ptr + 160#64) .full _ ∗ DirHeapOwn block c4' p4 st.kyberLastResort) ∗
    (ptsTo (ptr + 200#64) .full _ ∗ DirHeapOwn block c5' p5 st.oneTime) ∗ (ptsTo (ptr + 240#64) .full _ ∗ DirHeapOwn block c6' p6 st.sessions) ∗
    (ptsTo (ptr + 280#64) .full _ ∗ DirHeapOwn block c7' p7 st.pubDir)) (by sep_cancel) ?_
  exact sepConj_mono (dirOwn_of_hdrBytes block (by omega)) (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega)) (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
      (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega)) (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
        (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega)) (dirOwn_of_hdrBytes block (by bv_omega))))))))

/-! ## 2. Stage `+0x7d4 .. +0x8ac`: `Stores` & `out` Stack Shuffle + Second `memcpy` -/

private theorem split_dir40_16_16_8 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (dirSimdBytes a b c) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 16#64) .full (leBytes128 b) ∗ ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold dirSimdBytes; rw [ptsTo_append (by simp), ptsTo_append (by simp),
    show BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length = 32#64 from rfl,
    show BitVec.ofNat 64 (leBytes128 a).length = 16#64 from rfl]; simp only [AtomSep.sepConj_assoc]

private theorem split_dir40_32_8 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (dirSimdBytes a b c) = (ptsTo p .full (leBytes128 a ++ leBytes128 b) ∗ ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold dirSimdBytes; rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length = 32#64 from rfl]

private theorem split_320_uninit_at_310 (spF : BitVec 64) :
    ptsToUninit (spF + 0x310#64) 320 =
      (ptsToUninit (spF + 0x310#64) 32 ∗ ptsToUninit (spF + 0x330#64) 8 ∗ ptsToUninit (spF + 0x338#64) 16 ∗ ptsToUninit (spF + 0x348#64) 16 ∗
        ptsToUninit (spF + 0x358#64) 8 ∗ ptsToUninit (spF + 0x360#64) 32 ∗ ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 16 ∗
        ptsToUninit (spF + 0x398#64) 16 ∗ ptsToUninit (spF + 0x3a8#64) 8 ∗ ptsToUninit (spF + 0x3b0#64) 32 ∗ ptsToUninit (spF + 0x3d0#64) 8 ∗
        ptsToUninit (spF + 0x3d8#64) 16 ∗ ptsToUninit (spF + 0x3e8#64) 16 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗ ptsToUninit (spF + 0x400#64) 16 ∗
        ptsToUninit (spF + 0x410#64) 16 ∗ ptsToUninit (spF + 0x420#64) 8 ∗ ptsToUninit (spF + 0x428#64) 32 ∗ ptsToUninit (spF + 0x448#64) 8) := by
  have u32 : ∀ q : BitVec 64, ptsToUninit q 40 = (ptsToUninit q 32 ∗ ptsToUninit (q + 32#64) 8) := fun q => AtomSep.ptsToUninit_add (addr := q) (m := 32) (n := 8) (by decide)
  have u16 : ∀ q : BitVec 64, ptsToUninit q 40 = (ptsToUninit q 16 ∗ ptsToUninit (q + 16#64) 16 ∗ ptsToUninit (q + 32#64) 8) := fun q => by
    rw [AtomSep.ptsToUninit_add (addr := q) (m := 16) (n := 24) (by decide), AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 16) (n := 8) (by decide), show (q + 16#64) + 16#64 = q + 32#64 by rw [BitVec.add_assoc]; rfl]
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x310#64) (m := 40) (n := 280) (by decide), AtomSep.ptsToUninit_add (addr := (spF + 0x310#64) + 40#64) (m := 40) (n := 240) (by decide),
      AtomSep.ptsToUninit_add (addr := ((spF + 0x310#64) + 40#64) + 40#64) (m := 40) (n := 200) (by decide), AtomSep.ptsToUninit_add (addr := (((spF + 0x310#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 160) (by decide),
      AtomSep.ptsToUninit_add (addr := ((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 120) (by decide), AtomSep.ptsToUninit_add (addr := (((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 80) (by decide),
      AtomSep.ptsToUninit_add (addr := ((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 40) (by decide),
      u32 (spF + 0x310#64), u16 ((spF + 0x310#64) + 40#64), u32 (((spF + 0x310#64) + 40#64) + 40#64), u16 ((((spF + 0x310#64) + 40#64) + 40#64) + 40#64),
      u32 (((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64), u16 ((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64),
      u16 (((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64), u32 ((((((((spF + 0x310#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]

private def Src7d4 (spF : BitVec 64) (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128) (c0 c1 c2 c3 c4 c5 c7 : BitVec 64) : SepProp :=
  ptsTo (spF + 0x98#64) .full (leBytes64 c0) ∗ ptsTo (spF + 0xa0#64) .full (leBytes128 a1 ++ leBytes128 b1) ∗
  ptsTo (spF + 0xc0#64) .full (leBytes64 c1) ∗ ptsTo (spF + 0xc8#64) .full (leBytes128 a2) ∗ ptsTo (spF + 0xd8#64) .full (leBytes128 b2) ∗
  ptsTo (spF + 0xe8#64) .full (leBytes64 c2) ∗ ptsTo (spF + 0xf0#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x100#64) .full (leBytes128 b3) ∗
  ptsTo (spF + 0x110#64) .full (leBytes64 c3) ∗ ptsTo (spF + 0x118#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x138#64) .full (leBytes64 c4) ∗
  ptsTo (spF + 0x140#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x150#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x160#64) .full (leBytes64 c5) ∗ ptsTo (spF + 0x1b0#64) .full (leBytes64 c7)

private def Dst844 (spF : BitVec 64) (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128) (c1 c2 c3 : BitVec 64) : SepProp :=
  ptsTo (spF + 0x338#64) .full (leBytes128 a1) ∗ ptsTo (spF + 0x348#64) .full (leBytes128 b1) ∗ ptsTo (spF + 0x358#64) .full (leBytes64 c1) ∗
  ptsTo (spF + 0x360#64) .full (leBytes128 a2 ++ leBytes128 b2) ∗ ptsTo (spF + 0x380#64) .full (leBytes64 c2) ∗
  ptsTo (spF + 0x388#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x398#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x3a8#64) .full (leBytes64 c3) ∗
  ptsTo (spF + 0x3b0#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x3d8#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x3e8#64) .full (leBytes128 b5)

private def Uninit7d4 (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x338#64) 16 ∗ ptsToUninit (spF + 0x348#64) 16 ∗ ptsToUninit (spF + 0x358#64) 8 ∗ ptsToUninit (spF + 0x360#64) 32 ∗
  ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 16 ∗ ptsToUninit (spF + 0x398#64) 16 ∗ ptsToUninit (spF + 0x3a8#64) 8 ∗
  ptsToUninit (spF + 0x3b0#64) 32 ∗ ptsToUninit (spF + 0x3d8#64) 16 ∗ ptsToUninit (spF + 0x3e8#64) 16

set_option maxHeartbeats 400000 in
private theorem step_7d4_to_844 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {spF : BitVec 64}
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128) (c0 c1 c2 c3 c4 c5 c7 : BitVec 64) {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (h20 : rb.x20 = spF + 0x310#64) (h25 : rb.x25 = spF + 0x78#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ r : MachineRegs, r.sp = spF → r.x1 = spF + 0x310#64 → r.x2 = 320#64 → r.x8 = c4 → r.x9 = c0 → r.x10 = c5 → r.x11 = c7 →
      r.x19 = rb.x19 → r.x21 = rb.x21 → r.x22 = rb.x22 → r.x23 = rb.x23 → r.x24 = rb.x24 → r.x25 = spF + 0x78#64 → r.x29 = rb.x29 → MainSimdPreserved rb0 r →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x844#64) (ctx ∗ regsOwn r ∗ Src7d4 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 ∗ Dst844 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c1 c2 c3 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x7d4#64) (ctx ∗ regsOwn rb ∗ Src7d4 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 ∗ Uninit7d4 spF ∗ rest) post := by
  unfold Src7d4 Uninit7d4; let rb_in : MachineRegs := { rb with sp := spF, x20 := spF + 0x310#64, x25 := spF + 0x78#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h20 h25 ⊢; rw [hsp, h20, h25]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq; sym_steps 28
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => ?_
  exact reaches_perm (hk r (by rw [hr]) (by rw [hr]) (by rw [hr]; dsimp only; decide) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
    (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
    (msp_eq hsimd (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]))) (by unfold Src7d4 Dst844; sep_perm)

set_option maxHeartbeats 400000 in
private theorem step_7d4_to_8ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {spF cstrBufPtr outPtr : BitVec 64} {outCap outLen pairsLen : Nat}
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) {rest : SepProp} {post : BitVec 64 → SepProp}
    (hspF_al : spF.toNat % 16 = 0) (hspF_ge : 16384 ≤ spF.toNat) (hspF_bnd : spF.toNat + 1152 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (h19 : rb.x19 = cstrBufPtr) (h20 : rb.x20 = spF + 0x310#64) (h21 : rb.x21 = spF + 0x1b8#64)
    (h22 : rb.x22 = spF + 0x310#64) (h23 : rb.x23 = spF + 0x78#64) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen)
    (h25 : rb.x25 = spF + 0x78#64) (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb8ac : MachineRegs, rb8ac.sp = spF → rb8ac.x19 = cstrBufPtr → rb8ac.x24 = BitVec.ofNat 64 pairsLen →
      rb8ac.x25 = spF + 0x1c8#64 → rb8ac.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb8ac →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x8ac#64)
        (ctx ∗ regsOwn rb8ac ∗ StackBelow spF (mainStackRem m rstk) ∗
          ptsTo spF .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗ ptsTo (spF + 0x08#64) .full (leBytes64 outPtr) ∗
          ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗ ptsToUninit (spF + 0x18#64) 32 ∗ ptsToUninit (spF + 0x78#64) 336 ∗
          ptsTo (spF + 0x1c8#64) .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
          ptsToUninit (spF + 0x308#64) 328 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x7d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 56 ∗
        ptsTo (spF + 0x78#64) .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
        ptsToUninit (spF + 0x1b8#64) 320 ∗ ptsToU64 (spF + 0x2f8#64) .full (BitVec.ofNat 64 outCap) ∗
        ptsToU64 (spF + 0x300#64) .full outPtr ∗ ptsToU64 (spF + 0x308#64) .full (BitVec.ofNat 64 outLen) ∗
        ptsToUninit (spF + 0x310#64) 320 ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans (cliAllLoadedCtx_to_parse deps.loadedCtx) (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_8a8 := deps.placement.hrm.no_veneers mainAtom.id 0x8a8
  set S := storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
  have hsplit56 : ptsToUninit spF 56 = (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 16 ∗ ptsToUninit (spF + 0x18#64) 32) := by
    rw [AtomSep.ptsToUninit_add (addr := spF) (m := 8) (n := 48) (by decide), AtomSep.ptsToUninit_add (addr := spF + 0x08#64) (m := 16) (n := 32) (by decide), show (spF + 0x08#64) + 16#64 = spF + 0x18#64 by rw [BitVec.add_assoc]; rfl]
  have hsplit1b8 : ptsToUninit (spF + 0x1b8#64) 320 = (ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToUninit (spF + 0x1c8#64) 304) := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 8) (n := 312) (by decide), show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x1c0#64) (m := 8) (n := 304) (by decide), show (spF + 0x1c0#64) + 8#64 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl]
  have hsplit78 : ptsTo (spF + 0x78#64) .full S =
      (ptsTo (spF + 0x78#64) .full (leBytes128 a0) ∗ ptsTo (spF + 0x88#64) .full (leBytes128 b0) ∗ ptsTo (spF + 0x98#64) .full (leBytes64 c0) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 a1 ++ leBytes128 b1) ∗ ptsTo (spF + 0xc0#64) .full (leBytes64 c1) ∗
        ptsTo (spF + 0xc8#64) .full (leBytes128 a2) ∗ ptsTo (spF + 0xd8#64) .full (leBytes128 b2) ∗ ptsTo (spF + 0xe8#64) .full (leBytes64 c2) ∗
        ptsTo (spF + 0xf0#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x100#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x110#64) .full (leBytes64 c3) ∗
        ptsTo (spF + 0x118#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x138#64) .full (leBytes64 c4) ∗
        ptsTo (spF + 0x140#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x150#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x160#64) .full (leBytes64 c5) ∗
        ptsTo (spF + 0x168#64) .full (leBytes128 a6 ++ leBytes128 b6) ∗ ptsTo (spF + 0x188#64) .full (leBytes64 c6) ∗
        ptsTo (spF + 0x190#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗ ptsTo (spF + 0x1b0#64) .full (leBytes64 c7)) := by
    dsimp only [S, storesSimdBytes]; rw [← join_8x40_ptsTo (spF + 0x78#64) rfl rfl rfl rfl rfl rfl rfl rfl,
      split_dir40_16_16_8 (spF + 0x78#64), split_dir40_32_8 ((spF + 0x78#64) + 40#64), split_dir40_16_16_8 ((spF + 0x78#64) + 80#64),
      split_dir40_16_16_8 ((spF + 0x78#64) + 120#64), split_dir40_32_8 ((spF + 0x78#64) + 160#64), split_dir40_16_16_8 ((spF + 0x78#64) + 200#64),
      split_dir40_32_8 ((spF + 0x78#64) + 240#64), split_dir40_32_8 ((spF + 0x78#64) + 280#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  rw [hsplit56, hsplit1b8, hsplit78, split_320_uninit_at_310 spF]; unfold ptsToU64
  refine reaches_perm (step_7d4_to_844 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 hcode hspF_al hsp h20 h25 hsimd
    (rest := StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 16 ∗ ptsToUninit (spF + 0x18#64) 32 ∗
      ptsTo (spF + 0x78#64) .full (leBytes128 a0) ∗ ptsTo (spF + 0x88#64) .full (leBytes128 b0) ∗
      ptsTo (spF + 0x168#64) .full (leBytes128 a6 ++ leBytes128 b6) ∗ ptsTo (spF + 0x188#64) .full (leBytes64 c6) ∗
      ptsTo (spF + 0x190#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗
      ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsToUninit (spF + 0x1c0#64) 8 ∗ ptsToUninit (spF + 0x1c8#64) 304 ∗
      ptsTo (spF + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗ ptsTo (spF + 0x300#64) .full (leBytes64 outPtr) ∗
      ptsTo (spF + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗ ptsToUninit (spF + 0x310#64) 32 ∗ ptsToUninit (spF + 0x330#64) 8 ∗
      ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 8 ∗ ptsToUninit (spF + 0x400#64) 16 ∗ ptsToUninit (spF + 0x410#64) 16 ∗
      ptsToUninit (spF + 0x420#64) 8 ∗ ptsToUninit (spF + 0x428#64) 32 ∗ ptsToUninit (spF + 0x448#64) 8 ∗ rest)
    fun r hs1 hx1 hx2 hx8 hx9 hx10 hx11 hx19 hx21 hx22 hx23 hx24 hx25 hx29 hsm1 => ?_) (by unfold Src7d4 Uninit7d4; sep_perm)
  let rb_in : MachineRegs := { r with
    sp := spF, x1 := spF + 0x310#64, x2 := 320#64, x8 := c4, x9 := c0, x10 := c5, x11 := c7,
    x19 := cstrBufPtr, x21 := spF + 0x1b8#64, x22 := spF + 0x310#64, x23 := spF + 0x78#64,
    x24 := BitVec.ofNat 64 pairsLen, x25 := spF + 0x78#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : r = rb_in := by
    cases r; dsimp only [rb_in] at hs1 hx1 hx2 hx8 hx9 hx10 hx11 hx19 hx21 hx22 hx23 hx24 hx25 hx29 ⊢
    rw [hs1, hx1, hx2, hx8, hx9, hx10, hx11, hx19.trans h19, hx21.trans h21, hx22.trans h22, hx23.trans h23, hx24.trans h24, hx25, hx29.trans h29]
  rw [show regsOwn r = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq; sym_steps 25
  have hjoin310 :
      (ptsTo (spF + 0x310#64) .full (leBytes128 a0 ++ leBytes128 b0) ∗ ptsTo (spF + 0x330#64) .full (leBytes64 c0) ∗
        ptsTo (spF + 0x338#64) .full (leBytes128 a1) ∗ ptsTo (spF + 0x348#64) .full (leBytes128 b1) ∗ ptsTo (spF + 0x358#64) .full (leBytes64 c1) ∗
        ptsTo (spF + 0x360#64) .full (leBytes128 a2 ++ leBytes128 b2) ∗ ptsTo (spF + 0x380#64) .full (leBytes64 c2) ∗
        ptsTo (spF + 0x388#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x398#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x3a8#64) .full (leBytes64 c3) ∗
        ptsTo (spF + 0x3b0#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗ ptsTo (spF + 0x3d0#64) .full (leBytes64 c4) ∗
        ptsTo (spF + 0x3d8#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x3e8#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x3f8#64) .full (leBytes64 c5) ∗
        ptsTo (spF + 0x400#64) .full (leBytes128 a6) ∗ ptsTo (spF + 0x410#64) .full (leBytes128 b6) ∗ ptsTo (spF + 0x420#64) .full (leBytes64 c6) ∗
        ptsTo (spF + 0x428#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗ ptsTo (spF + 0x448#64) .full (leBytes64 c7)) = ptsTo (spF + 0x310#64) .full S := by
    dsimp only [S, storesSimdBytes]; rw [← join_8x40_ptsTo (spF + 0x310#64) rfl rfl rfl rfl rfl rfl rfl rfl,
      split_dir40_32_8 (spF + 0x310#64), split_dir40_16_16_8 ((spF + 0x310#64) + 40#64), split_dir40_32_8 ((spF + 0x310#64) + 80#64),
      split_dir40_16_16_8 ((spF + 0x310#64) + 120#64), split_dir40_32_8 ((spF + 0x310#64) + 160#64), split_dir40_16_16_8 ((spF + 0x310#64) + 200#64),
      split_dir40_16_16_8 ((spF + 0x310#64) + 240#64), split_dir40_32_8 ((spF + 0x310#64) + 280#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  have hS320 : S.length = 320 := storesSimdBytes_length ..
  have hjoin78_forget : ∀ w1c0 : BitVec 64, (ptsTo (spF + 0x78#64) .full S ∗ ptsToUninit (spF + 0x1b8#64) 8 ∗ ptsTo (spF + 0x1c0#64) .full (leBytes64 w1c0)) ⊢ |==> ptsToUninit (spF + 0x78#64) 336 := fun w1c0 => by
    have h1 := AtomSep.ptsTo_uninit_of_full (spF + 0x78#64) S; have h2 := AtomSep.ptsTo_uninit_of_full (spF + 0x1c0#64) (leBytes64 w1c0)
    rw [hS320] at h1; rw [show (leBytes64 w1c0).length = 8 from rfl] at h2
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 320) (n := 16) (by decide), show (spF + 0x78#64) + BitVec.ofNat 64 320 = spF + 0x1b8#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 8) (n := 8) (by decide), show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by rw [BitVec.add_assoc]; rfl]; sep_frame
  have hdst320 : (ptsToUninit (spF + 0x1c8#64) 304 ∗ ptsTo (spF + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗ ptsTo (spF + 0x300#64) .full (leBytes64 outPtr)) ⊢ |==> ptsToUninit (spF + 0x1c8#64) 320 := by
    have h1 := AtomSep.ptsTo_uninit_of_full (spF + 0x2f8#64) (leBytes64 (BitVec.ofNat 64 outCap)); have h2 := AtomSep.ptsTo_uninit_of_full (spF + 0x300#64) (leBytes64 outPtr)
    rw [show (leBytes64 (BitVec.ofNat 64 outCap)).length = 8 from rfl] at h1; rw [show (leBytes64 outPtr).length = 8 from rfl] at h2
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 304) (n := 16) (by decide), show (spF + 0x1c8#64) + BitVec.ofNat 64 304 = spF + 0x2f8#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x2f8#64) (m := 8) (n := 8) (by decide), show (spF + 0x2f8#64) + 8#64 = spF + 0x300#64 by rw [BitVec.add_assoc]; rfl]; sep_frame
  refine Reaches.mono_pre (P' := (ptsTo (spF + 0x310#64) .full S ∗ ptsTo (spF + 0x78#64) .full S) ∗ _) (by unfold Src7d4 Dst844; rw [← hjoin310, hsplit78]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_focus (hjoin78_forget _) (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_focus hdst320 (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  rw [← ptsToU64_pair_eq (spF + 0x08#64), show (spF + 0x08#64) + 8#64 = spF + 0x10#64 by rw [BitVec.add_assoc]; rfl]; unfold ptsToU64
  have h1c8_bnd : (spF + 0x1c8#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x1c8 320 hspF_al hspF_ge hspF_bnd).2.2
  have h310_bnd : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd).2.2
  have hmc_stk : (0 : Nat) ≤ mainStackRem m rstk := Nat.zero_le _
  have hS_len : S.length = (320#64 : BitVec 64).toNat := hS320
  sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full S deps.placement.parse.sym_memcpy))
  have hsm8ac : MainSimdPreserved rb0 rb_ret := (fun h2 h1 => mainSimdPreserved_trans h1 h2) (mainSimdPreserved_of_cs hcs) (msp_eq hsm1 rfl rfl rfl rfl rfl rfl rfl rfl)
  clear hcs; sym_open_inv as ⟨_⟩
  have hforget308 : (ptsTo (spF + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗ ptsTo (spF + 0x310#64) .full S) ⊢ |==> ptsToUninit (spF + 0x308#64) 328 := by
    have h1 := AtomSep.ptsTo_uninit_of_full (spF + 0x308#64) (leBytes64 (BitVec.ofNat 64 outLen)); have h2 := AtomSep.ptsTo_uninit_of_full (spF + 0x310#64) S
    rw [show (leBytes64 (BitVec.ofNat 64 outLen)).length = 8 from rfl] at h1; rw [hS320] at h2
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x308#64) (m := 8) (n := 320) (by decide), show (spF + 0x308#64) + 8#64 = spF + 0x310#64 by rw [BitVec.add_assoc]; rfl]; sep_frame
  refine reaches_bupd_focus hforget308 (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb8ac hrb8ac => ?_
  exact reaches_perm (hk rb8ac (by rw [hrb8ac]) (by rw [hrb8ac]) (by rw [hrb8ac]) (by rw [hrb8ac]) (by rw [hrb8ac]) (msp_inspect hsm8ac (by rw [hrb8ac]))) (by sep_perm)

/-! ## 3. Stage `+0x7ac .. +0xba4`: `libsignal_cli::run` Call, Error Cleanup, & Commit + Stdout -/

private theorem forget_err_frame (spF w40 w48 w58 : BitVec 64) {tail336 : List (BitVec 8)} (htail : tail336.length = 336) :
    (ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 56 ∗
      ptsToUninit (spF + 0xb0#64) 264 ∗ ptsToU64 (spF + 0x1b8#64) .full vecNoneNicheWord ∗ ptsTo ((spF + 0x1b8#64) + 8#64) .full tail336 ∗
      ptsToUninit (spF + 0x310#64) 320 ∗ ptsToUninit (spF + 0x450#64) 48) ⊢
      |==> (ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x58#64) 1064) := by
  unfold ptsToU64
  have u40 := AtomSep.ptsTo_uninit_of_full (spF + 0x40#64) (leBytes64 w40); have u48 := AtomSep.ptsTo_uninit_of_full (spF + 0x48#64) (leBytes64 w48)
  have u58 := AtomSep.ptsTo_uninit_of_full (spF + 0x58#64) (leBytes64 w58); have u1b8 := AtomSep.ptsTo_uninit_of_full (spF + 0x1b8#64) (leBytes64 vecNoneNicheWord)
  have u1c0 := AtomSep.ptsTo_uninit_of_full ((spF + 0x1b8#64) + 8#64) tail336
  rw [show (leBytes64 w40).length = 8 from rfl] at u40; rw [show (leBytes64 w48).length = 8 from rfl] at u48
  rw [show (leBytes64 w58).length = 8 from rfl] at u58; rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at u1b8; rw [htail] at u1c0
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x40#64) (m := 8) (n := 8) (by decide), show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 1056) (by decide), show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 24) (n := 1032) (by decide), show (spF + 0x60#64) + BitVec.ofNat 64 24 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 56) (n := 976) (by decide), show (spF + 0x78#64) + BitVec.ofNat 64 56 = spF + 0xb0#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0xb0#64) (m := 264) (n := 712) (by decide), show (spF + 0xb0#64) + BitVec.ofNat 64 264 = spF + 0x1b8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 8) (n := 704) (by decide), AtomSep.ptsToUninit_add (addr := (spF + 0x1b8#64) + 8#64) (m := 336) (n := 368) (by decide),
      show ((spF + 0x1b8#64) + 8#64) + BitVec.ofNat 64 336 = spF + 0x310#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x310#64) (m := 320) (n := 48) (by decide), show (spF + 0x310#64) + BitVec.ofNat 64 320 = spF + 0x450#64 by rw [BitVec.add_assoc]; rfl]; sep_frame

@[expose] def BoundedRunDom (rd : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧ rd entries call st input tape

set_option maxHeartbeats 400000 in
theorem main_run_and_commit_at_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortRunEnv abortTidEnv} (deps : MainCalleeDeps onExit pl ctx m (BoundedRunDom rd) re rp rs rstk abortRunEnv)
    {rb0 rb7ac : MachineRegs} {cstrBufPtr inPtr cPtr w40 w48 w58 : BitVec 64}
    {inCap pa2 sa2 : Nat} {call : CliCallVal} {inp coinsBs prevOut : List (BitVec 8)}
    (habort : abortTidEnv ∗ stdoutStream prevOut ⊢ abortRunEnv)
    {entries : FsPath → Option FsEntry} {pairs : List (BitVec 64 × List (BitVec 8))} {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048) (hin_cap : inCap ≤ STDIN_CAP)
    (hdom : rd entries call {} inp coinsBs) (hphys : rp inp.length + COMMIT_PHYS ≤ pa2) (hslots : rs inp.length + COMMIT_SLOTS ≤ sa2)
    (hcommit_val : ∀ st' out, re entries call {} inp coinsBs = .ok (st', out) → CommitStoresValid entries st')
    (hsp : rb7ac.sp = rb0.sp - 1248#64) (hx0 : rb7ac.x0 = (rb0.sp - 1248#64) + 0x1b8#64)
    (hx1 : rb7ac.x1 = (rb0.sp - 1248#64) + 0x78#64) (hx2 : rb7ac.x2 = (rb0.sp - 1248#64) + 0x310#64)
    (hx3 : rb7ac.x3 = inPtr) (hx4 : rb7ac.x4 = BitVec.ofNat 64 inp.length)
    (hx19 : rb7ac.x19 = cstrBufPtr) (hx20 : rb7ac.x20 = (rb0.sp - 1248#64) + 0x310#64)
    (hx22 : rb7ac.x22 = (rb0.sp - 1248#64) + 0x310#64) (hx23 : rb7ac.x23 = (rb0.sp - 1248#64) + 0x78#64)
    (hx24 : rb7ac.x24 = BitVec.ofNat 64 pairs.length) (hx29 : rb7ac.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb7ac)
    (herr : re entries call {} inp coinsBs = .err → ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) (rb' : MachineRegs),
      pa2 - rp inp.length ≤ pa' → sa2 - rs inp.length ≤ sa' → rb'.x0 = 1#64 →
      (m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsEntries .full entries ∗ stdoutStream prevOut ∗ rest) ⊢ postRes rb')
    (hok : ∀ st' out, re entries call {} inp coinsBs = .ok (st', out) →
      ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) (rb' : MachineRegs),
        pa2 - (rp inp.length + COMMIT_PHYS) ≤ pa' → sa2 - (rs inp.length + COMMIT_SLOTS) ≤ sa' → rb'.x0 = 0#64 →
        (m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
          openatCap ∗ fsEntries .full (commitStoresEntries entries st') ∗ stdoutStream (prevOut ++ out) ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x7ac#64)
      (ctx ∗ regsOwn rb7ac ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 56 ∗ ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 w40) ∗ ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 w48) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 inPtr) ∗ ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 w58) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 24 ∗ CliCallOwn m.Block ((rb0.sp - 1248#64) + 0x78#64) .full call ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0xb0#64) 264 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 344 ∗
        StoresOwn pl m.Block ((rb0.sp - 1248#64) + 0x310#64) .full {} ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x450#64) 48 ∗
        readSavedFrame rb0 ∗ RustVecU8Buf m.Block inCap inPtr inp ∗ CoinsState pl .discarded cPtr coinsBs ∗
        CliHwStorageInv pl ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ openatCap ∗ fsEntries .full entries ∗
        stdoutStream prevOut ∗ m.Heap pa2 sa2 ∗ (if (re entries call {} inp coinsBs).isPanic then abortTidEnv else emp) ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans (cliAllLoadedCtx_to_parse deps.loadedCtx) (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_7ac := deps.placement.hrm.no_veneers mainAtom.id 0x7ac; have hven_7d0 := deps.placement.hrm.no_veneers mainAtom.id 0x7d0
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd; set spF := rb0.sp - 1248#64
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := spF_off_props 0x1b8 344 hspF_al hspF_ge hspF_bnd
  obtain ⟨hcall_nz, hcall_al, hcall_bnd⟩ := spF_off_props 0x78 56 hspF_al hspF_ge hspF_bnd
  obtain ⟨hst_nz, hst_al, hst_bnd⟩ := spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd
  have hrun_stk : rstk ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  have hcin_lt : inCap < 2 ^ 63 := by unfold STDIN_CAP at hin_cap; omega
  refine reaches_ent1 (rustVecU8Buf_open_ptsTo m.Block inCap inPtr inp) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨hin_bnd, hin_le⟩
  have hbdom : BoundedRunDom rd entries call {} inp coinsBs := ⟨by unfold STDIN_CAP at hin_cap; omega, hdom⟩
  have hin30 : inp.length < 2 ^ 30 := by unfold STDIN_CAP at hin_cap; omega
  have hdqFs : (re entries call {} inp coinsBs).isPanic = true → (.full : Dfrac) = .full := fun _ => rfl
  have hrp_le : rp inp.length ≤ pa2 := by omega
  have hrs_le : rs inp.length ≤ sa2 := by omega
  let postOut : SepProp := if (re entries call {} inp coinsBs).isPanic then emp else stdoutStream prevOut
  have hsplit_out : (stdoutStream prevOut ∗ if (re entries call {} inp coinsBs).isPanic then abortTidEnv else emp) ⊢
      postOut ∗ if (re entries call {} inp coinsBs).isPanic then abortRunEnv else emp := by
    dsimp only [postOut]; by_cases hp : (re entries call {} inp coinsBs).isPanic = true <;> simp only [hp, ↓reduceIte]
    · rw [AtomSep.emp_sepConj, AtomSep.sepConj_comm]; exact habort
    · exact Entails.rfl
  refine reaches_ent1 hsplit_out (by sep_frame; exact Entails.rfl) ?_
  let rb_in : MachineRegs := { rb7ac with
    sp := spF, x0 := spF + 0x1b8#64, x1 := spF + 0x78#64, x2 := spF + 0x310#64,
    x3 := inPtr, x4 := BitVec.ofNat 64 inp.length, x19 := cstrBufPtr, x20 := spF + 0x310#64, x22 := spF + 0x310#64,
    x23 := spF + 0x78#64, x24 := BitVec.ofNat 64 pairs.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb7ac = rb_in := by cases rb7ac; dsimp only [rb_in] at hsp hx0 hx1 hx2 hx3 hx4 hx19 hx20 hx22 hx23 hx24 hx29 ⊢; rw [hsp, hx0, hx1, hx2, hx3, hx4, hx19, hx20, hx22, hx23, hx24, hx29]
  rw [show regsOwn rb7ac = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_call (deps.run_ok (spF + 0x1b8#64) (spF + 0x78#64) (spF + 0x310#64) inPtr cPtr .full .full .discarded entries call {} inp coinsBs pa2 sa2)
  have hsm7b0 := mainSimdPreserved_step hsimd hcs; clear hcs
  cases hre : re entries call {} inp coinsBs with
  | panic => dsimp only; exact reaches_pure_4th False.elim
  | err =>
    rw [show postOut = stdoutStream prevOut by dsimp [postOut]; rw [hre]; rfl]; dsimp only [CliRunResultOwn]; sym_open_inv as ⟨pa3, sa3, np', tp', tail336, hpa3, hsa3, _, htail336⟩
    refine reaches_ent1 (rustVecU8Buf_close_ptsTo m.Block inCap inPtr inp) (by sep_frame; exact Entails.rfl) ?_
    unfold ptsToU64; sym_steps 2; sym_branch hbr_err
    refine reaches_bupd_focus (forget_err_frame spF w40 w48 w58 htail336) (by unfold ptsToU64; sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbB28 hrbB28 => ?_
    exact reaches_perm (main_run_err_at_b28 (rb := rbB28) (cstrBufPtr := cstrBufPtr) (stdinPtr := inPtr) (stdinCap := inCap) (pa := pa3) (sa := sa3) (stdinBs := inp) (pairs := pairs)
      (rest := CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries .full entries ∗ stdoutStream prevOut ∗ rest)
      deps hsp0_al hsp0_bnd hne hn_le hcin_lt (by rw [hrbB28]) (by rw [hrbB28]) (by rw [hrbB28]) (msp_inspect hsm7b0 (by rw [hrbB28]))
      (fun pa' rb' hle hr0 => herr hre pa' sa3 np' tp' rb' (Nat.le_trans hpa3 hle) hsa3 hr0)) (by sep_perm)
  | ok val =>
    rw [show postOut = stdoutStream prevOut by dsimp [postOut]; rw [hre]; rfl]; rcases val with ⟨st', out⟩; dsimp only [CliRunResultOwn]; sym_open_inv as ⟨pa3, sa3, np', tp', hpa3, hsa3, _⟩
    refine reaches_ent1 (rustVecU8Buf_close_ptsTo m.Block inCap inPtr inp) (by sep_frame; exact Entails.rfl) ?_
    rw [show (spF + 0x1b8#64) + 320#64 = spF + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_ent1 (rustVecU8Own_to_vecHeapOwn m.Block (spF + 0x2f8#64) out) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨outCap, outPtr, _, _⟩
    refine reaches_ent1 (storesOwn_to_simdBytes pl m.Block (spF + 0x1b8#64) st') (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨cap0, buf0, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, c0, c1, c2, c3, c4, c5, c6, c7, hc0_63, ha0_eq⟩
    set S := storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
    have hS_head : S = leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ (leBytes128 b0 ++ leBytes64 c0 ++
        (dirSimdBytes a1 b1 c1 ++ dirSimdBytes a2 b2 c2 ++ dirSimdBytes a3 b3 c3 ++ dirSimdBytes a4 b4 c4 ++ dirSimdBytes a5 b5 c5 ++ dirSimdBytes a6 b6 c6 ++ dirSimdBytes a7 b7 c7))) := by
      dsimp only [S, storesSimdBytes, dirSimdBytes]; rw [ha0_eq, AtomSep.Pure.leBytes128_append]; simp only [List.append_assoc]
    have hsplit_head : ptsTo (spF + 0x1b8#64) .full S =
        (ptsTo (spF + 0x1b8#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗ ptsTo ((spF + 0x1b8#64) + 8#64) .full
          (leBytes64 buf0 ++ (leBytes128 b0 ++ leBytes64 c0 ++ (dirSimdBytes a1 b1 c1 ++ dirSimdBytes a2 b2 c2 ++ dirSimdBytes a3 b3 c3 ++ dirSimdBytes a4 b4 c4 ++ dirSimdBytes a5 b5 c5 ++ dirSimdBytes a6 b6 c6 ++ dirSimdBytes a7 b7 c7)))) := by
      rw [hS_head, ptsTo_append (by simp [dirSimdBytes]), show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap0)).length = 8#64 from rfl]
    rw [hsplit_head]; sym_steps 2; sym_branch hbr_ok
    · simp only [beq_iff_eq] at hbr_ok; exact absurd hbr_ok (ofNat_add_one_ne_zero hc0_63)
    · refine Reaches.mono_pre (P' := ptsTo (spF + 0x1b8#64) .full S ∗ _) (by rw [hsplit_head]; sep_frame; exact Entails.rfl) ?_
      have hjoin78_320 : ptsToUninit (spF + 0x78#64) 320 = (ptsToUninit (spF + 0x78#64) 56 ∗ ptsToUninit (spF + 0xb0#64) 264) := by
        rw [AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 56) (n := 264) (by decide), show (spF + 0x78#64) + BitVec.ofNat 64 56 = spF + 0xb0#64 by rw [BitVec.add_assoc]; rfl]
      refine Reaches.mono_pre (P' := ptsToUninit (spF + 0x78#64) 320 ∗ _) (by rw [hjoin78_320]; sep_frame; exact Entails.rfl) ?_
      have h78_bnd : (spF + 0x78#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x78 320 hspF_al hspF_ge hspF_bnd).2.2
      have h1b8_bnd : (spF + 0x1b8#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x1b8 320 hspF_al hspF_ge hspF_bnd).2.2
      have hmc_stk : (0 : Nat) ≤ mainStackRem m rstk := Nat.zero_le _; have hS_len : S.length = (320#64 : BitVec 64).toNat := storesSimdBytes_length ..
      sym_steps 5; sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full S deps.placement.parse.sym_memcpy))
      have hsm7d4 := mainSimdPreserved_step hsm7b0 hcs; clear hcs; sym_open_inv as ⟨_⟩
      refine reaches_bupd_focus (show ptsTo (spF + 0x1b8#64) .full S ⊢ |==> ptsToUninit (spF + 0x1b8#64) 320 by have h := AtomSep.ptsTo_uninit_of_full (spF + 0x1b8#64) S; rwa [storesSimdBytes_length ..] at h)
        (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb7d4 hrb7d4 => ?_
      rw [show (spF + 0x2f8#64) + 8#64 = spF + 0x300#64 by rw [BitVec.add_assoc]; rfl, show (spF + 0x2f8#64) + 16#64 = spF + 0x308#64 by rw [BitVec.add_assoc]; rfl]
      refine reaches_perm (step_7d4_to_8ac (rb := rb7d4) (spF := spF) (outPtr := outPtr) (outCap := outCap) (outLen := out.length) (pairsLen := pairs.length)
        deps a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
        (rest := ptsTo (spF + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗ ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗
          ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗ ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗
          ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x450#64) 48 ∗
          StoresRelocInv pl m.Block st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 ∗
          VecHeapOwn m.Block outCap outPtr out ∗ readSavedFrame rb0 ∗ RustVecU8Buf m.Block inCap inPtr inp ∗ CoinsState pl .discarded np' tp' ∗
          CliHwStorageInv pl ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ openatCap ∗ fsEntries .full entries ∗ stdoutStream prevOut ∗ m.Heap pa3 sa3 ∗ rest)
        hspF_al hspF_ge hspF_bnd (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4])
        (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4]) (by rw [hrb7d4]) (msp_inspect hsm7d4 (by rw [hrb7d4]))
        fun rb8ac hs8 h19_8 h24_8 h25_8 h29_8 hsm8 => ?_) (by sep_perm)
      have h1c8_320 : (spF + 0x1c8#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x1c8 320 hspF_al hspF_ge hspF_bnd).2.2
      refine reaches_ent1 (storesOwn_of_simdBytes pl m.Block h1c8_320 st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) (by sep_frame; exact Entails.rfl) ?_
      have hforget_slots : (ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x450#64) 48) ⊢
          |==> (ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x450#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit (spF + 0x470#64) 16) := by
        have u40 := AtomSep.ptsTo_uninit_of_full (spF + 0x40#64) (leBytes64 w40); have u48 := AtomSep.ptsTo_uninit_of_full (spF + 0x48#64) (leBytes64 w48); have u58 := AtomSep.ptsTo_uninit_of_full (spF + 0x58#64) (leBytes64 w58)
        rw [show (leBytes64 w40).length = 8 from rfl] at u40; rw [show (leBytes64 w48).length = 8 from rfl] at u48; rw [show (leBytes64 w58).length = 8 from rfl] at u58
        rw [AtomSep.ptsToUninit_add (addr := spF + 0x40#64) (m := 8) (n := 8) (by decide), show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x450#64) (m := 8) (n := 40) (by decide), show (spF + 0x450#64) + 8#64 = (rb0.sp - 96#64) - 0x28#64 by dsimp [spF]; bv_omega,
            AtomSep.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 24) (n := 16) (by decide), show ((rb0.sp - 96#64) - 0x28#64) + BitVec.ofNat 64 24 = spF + 0x470#64 by dsimp [spF]; bv_omega]; sep_frame
      refine reaches_bupd_focus hforget_slots (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_perm (main_stores_commit (rb := rb8ac) (cstrBufPtr := cstrBufPtr) (pairsLen := pairs.length) (pa := pa3) (sa := sa3) (entries := entries) (st' := st')
        (rest := ptsTo spF .full (leBytes64 (BitVec.ofNat 64 out.length)) ∗ ptsTo (spF + 0x08#64) .full (leBytes64 outPtr) ∗
          ptsTo (spF + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗ ptsTo (spF + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
          ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗ ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 336 ∗
          ptsToUninit (spF + 0x308#64) 328 ∗ ptsToUninit (spF + 0x450#64) 8 ∗ ptsToUninit (spF + 0x470#64) 16 ∗
          VecHeapOwn m.Block outCap outPtr out ∗ readSavedFrame rb0 ∗ RustVecU8Buf m.Block inCap inPtr inp ∗
          CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ stdoutStream prevOut ∗ rest)
        deps hsp0_al hsp0_bnd (hcommit_val st' out hre) (by omega) (by omega) hs8 h19_8 h24_8 h25_8 h29_8 hsm8
        fun rbF74 hsF h19F h22F h24F h29F hsmF => ?_) (by sep_perm)
      have hj1064 : ptsToUninit (spF + 0x58#64) 1064 =
          (ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 336 ∗ ptsToUninit (spF + 0x1c8#64) 320 ∗
            ptsToUninit (spF + 0x308#64) 328 ∗ ptsToUninit (spF + 0x450#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ ptsToUninit (spF + 0x470#64) 16) := by
        rw [AtomSep.ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 1056) (by decide), show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 24) (n := 1032) (by decide), show (spF + 0x60#64) + BitVec.ofNat 64 24 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 336) (n := 696) (by decide), show (spF + 0x78#64) + BitVec.ofNat 64 336 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 320) (n := 376) (by decide), show (spF + 0x1c8#64) + BitVec.ofNat 64 320 = spF + 0x308#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x308#64) (m := 328) (n := 48) (by decide), show (spF + 0x308#64) + BitVec.ofNat 64 328 = spF + 0x450#64 by rw [BitVec.add_assoc]; rfl,
            AtomSep.ptsToUninit_add (addr := spF + 0x450#64) (m := 8) (n := 40) (by decide), show (spF + 0x450#64) + 8#64 = (rb0.sp - 96#64) - 0x28#64 by dsimp [spF]; bv_omega,
            AtomSep.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 24) (n := 16) (by decide), show ((rb0.sp - 96#64) - 0x28#64) + BitVec.ofNat 64 24 = spF + 0x470#64 by dsimp [spF]; bv_omega]
      exact reaches_perm (main_post_commit_stdout_ok (rb := rbF74) (cstrBufPtr := cstrBufPtr) (outPtr := outPtr) (stdinPtr := inPtr)
        (outCap := outCap) (stdinCap := inCap) (pa := pa3 - COMMIT_PHYS) (sa := sa3 - COMMIT_SLOTS) (out := out) (prevOut := prevOut) (stdinBs := inp) (pairs := pairs)
        (rest := CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries .full (commitStoresEntries entries st') ∗ rest)
        deps hsp0_al hsp0_bnd hn_le hcin_lt hsF h19F h22F h24F h29F hsmF
        (fun pa' rb' hle hr0 => Entails.trans (by sep_perm) (hok st' out hre pa' (sa3 - COMMIT_SLOTS) np' tp' rb' (by omega) (by omega) hr0))) (by rw [hj1064]; sep_perm)

/-! ## 4. Top-Level `AbiSpec`s (`cliMainSpec`, `cliMainMalformedSpec`) & `AbiCallOk` Theorems -/

@[expose] def cliMainPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (v : ValidCliArgv) (entries : FsPath → Option FsEntry)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut : List (BitVec 8)) (physAvail slotsAvail : Nat) (rbOut : MachineRegs) : SepProp :=
  let coinsBs := rawCoins?.getD []; let effIn := validEffInput v origStdin
  let bud (code : BitVec 64) (pa' sa' : Nat) : Prop := physAvail - mainValidPhys rp origStdin.length ≤ pa' ∧ slotsAvail - mainValidSlots rs origStdin.length ≤ sa' ∧ rbOut.x0 = code
  match parseCliAddress uuidTryParse v.addrBytes with
  | none => ∃ₛ (pa' sa' : Nat), ⌜bud 2#64 pa' sa'⌝ ∗ m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full entries ∗ stdoutStream prevOut
  | some (peerName, peerDev) =>
    if _hcap : coinsBs.length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true then
      if validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length then
        ∃ₛ (pa' sa' : Nat) (cPtr : BitVec 64) (stdinRem : SepProp), ⌜bud 1#64 pa' sa'⌝ ∗ m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr coinsBs ∗ stdinRem ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full entries ∗ stdoutStream prevOut
      else match re entries (v.toCallVal peerName peerDev) {} effIn coinsBs with
        | .panic => ⌜False⌝
        | .err => ∃ₛ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) (stdinRem : SepProp), ⌜bud 1#64 pa' sa'⌝ ∗ m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ stdinRem ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full entries ∗ stdoutStream prevOut
        | .ok (st', out) => ∃ₛ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) (stdinRem : SepProp), ⌜bud 0#64 pa' sa'⌝ ∗ m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ stdinRem ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full (commitStoresEntries entries st') ∗ stdoutStream (prevOut ++ out)
    else ∃ₛ (pa' sa' : Nat) (stdinRem : SepProp), ⌜bud 2#64 pa' sa'⌝ ∗ m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ stdinRem ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full entries ∗ stdoutStream prevOut

/-- `AbiSpec` for `main` (`mainAtom` / `pl.symAddr cliMainSym`) on well-shaped `init`/`send`/`recv` command lines (`v : ValidCliArgv`). -/
@[expose] def cliMainSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (rd : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (rstk : Nat) (abortEnv : SepProp) (argv0Ptr : BitVec 64) (v : ValidCliArgv)
    (pairs : List (BitVec 64 × List (BitVec 8))) (entries : FsPath → Option FsEntry)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m rstk
  pre := fun rb =>
    let coinsBs := rawCoins?.getD []; let effIn := validEffInput v origStdin
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧ pairs.length = v.rawArgs.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length), pairs[k].2 = bytesOfString v.rawArgs[k]) ∧
      (∀ a ∈ v.rawArgs, PrintableAsciiArg a) ∧ ArgvFitsInitialStack v.rawArgs ∧ (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
      entries (normalizePath (cStringOfBytes coinsPathBytes)) = rawCoins?.map FsEntry.file ∧
      mainValidPhys rp origStdin.length ≤ physAvail ∧ mainValidSlots rs origStdin.length ≤ slotsAvail ∧
      (∀ peerName peerDev, parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev) →
        coinsBs.length ≤ FILE_CAP → validWithinStdinCap v origStdin = true → ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) →
        rd entries (v.toCallVal peerName peerDev) {} effIn coinsBs ∧
        (∀ st' out, re entries (v.toCallVal peerName peerDev) {} effIn coinsBs = .ok (st', out) → CommitStoresValid entries st'))⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗
    CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full entries ∗ stdoutStream prevOut ∗ m.Heap physAvail slotsAvail ∗
    (match parseCliAddress uuidTryParse v.addrBytes with
     | some (peerName, peerDev) =>
       if coinsBs.length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true ∧ ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) ∧
           (re entries (v.toCallVal peerName peerDev) {} effIn coinsBs).isPanic then abortEnv else emp
     | none => emp)
  post := fun _ rbOut => cliMainPost m re rp rs v entries rawCoins? origStdin prevOut physAvail slotsAvail rbOut

#derive_abi_frames cliMainSpec

/-- `AbiSpec` for `main` rejecting any malformed command line (`ArgvShapeOk args = false`) with exit code `2`. -/
@[expose] def cliMainMalformedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (rstk : Nat)
    (argv0Ptr : BitVec 64) (args : List String) (pairs : List (BitVec 64 × List (BitVec 8))) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := mainStackNeed m rstk
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧ pairs.length = args.length ∧
      (∀ k (hk : k < pairs.length) (hk' : k < args.length), pairs[k].2 = bytesOfString args[k]) ∧
      (∀ a ∈ args, PrintableAsciiArg a) ∧ ArgvFitsInitialStack args ∧ ArgvShapeOk args = false ∧
      (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧ MAIN_MALFORMED_PHYS ≤ physAvail ∧ MAIN_MALFORMED_SLOTS ≤ slotsAvail⌝ ∗
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap physAvail slotsAvail
  post := fun _ rbOut => ∃ₛ (pa' sa' : Nat), ⌜physAvail - MAIN_MALFORMED_PHYS ≤ pa' ∧ slotsAvail - MAIN_MALFORMED_SLOTS ≤ sa' ∧ rbOut.x0 = 2#64⌝ ∗ m.Heap pa' sa'

#derive_abi_frames cliMainMalformedSpec

private theorem effInput_cost_le (f : Nat → Nat) (v : ValidCliArgv) (origStdin : List (BitVec 8))
    (hwin : validWithinStdinCap v origStdin = true) :
    f (validEffInput v origStdin).length ≤ Nat.max (f 0) (f (Nat.min STDIN_CAP origStdin.length)) := by
  cases v with
  | init _ _ => simp [validEffInput]
  | send _ | recv _ => simp only [validWithinStdinCap, decide_eq_true_eq] at hwin; simp [validEffInput, Nat.min_eq_right hwin]

set_option maxHeartbeats 400000 in
theorem cli_exec_main_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortRunEnv abortTidEnv} (deps : MainCalleeDeps onExit pl ctx m (BoundedRunDom rd) re rp rs rstk abortRunEnv)
    (argv0Ptr : BitVec 64) (v : ValidCliArgv) (pairs : List (BitVec 64 × List (BitVec 8)))
    (entries : FsPath → Option FsEntry) (rawCoins? : Option (List (BitVec 8)))
    (origStdin prevOut : List (BitVec 8)) (habort : abortTidEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (cliMainSpec m rd re rp rs rstk abortTidEnv argv0Ptr v pairs entries rawCoins? origStdin prevOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al; dsimp only [cliMainSpec]
  apply Reaches.assert_pure (φ := mainStackNeed m rstk ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp0_bnd
  refine reaches_pure_4th fun ⟨hx0, hx1, hpairs_len, hpairs_bs, hascii, hfit, hargv_bnd, hcoins_ent, hphys_all, hslots_all, hrun_pre⟩ => ?_
  let ctx' : SepProp := ctx ∗ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs
  have deps' : MainCalleeDeps onExit pl ctx' m (BoundedRunDom rd) re rp rs rstk abortRunEnv := mainCalleeDeps_mono_ctx (sepConj_elim_left _ _) deps
  have hctx_argv : ctx' ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs := sepConj_elim_right _ _
  have hne : 1 ≤ pairs.length := by cases v <;> (simp [ValidCliArgv.rawArgs] at hpairs_len; omega)
  have hn_le : pairs.length ≤ 2048 := by cases v <;> (simp [ValidCliArgv.rawArgs] at hpairs_len; omega)
  unfold mainValidPhys at hphys_all; unfold mainValidSlots at hslots_all
  set abortOpt : SepProp := match parseCliAddress uuidTryParse v.addrBytes with
    | some (peerName, peerDev) =>
      if (rawCoins?.getD []).length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true ∧ ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) ∧
          (re entries (v.toCallVal peerName peerDev) {} (validEffInput v origStdin) (rawCoins?.getD [])).isPanic then abortTidEnv else emp
    | none => emp
  refine reaches_perm (main_parse_valid_ok deps' v (rb0 := rb0) (argv0Ptr := argv0Ptr) (pairs := pairs) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (rest := CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries .full entries ∗ stdoutStream prevOut ∗ abortOpt)
    (postRes := cliMainPost m re rp rs v entries rawCoins? origStdin prevOut physAvail slotsAvail)
    hsp0_al hsp0_bnd hx0 hx1 hpairs_len (fun k hk => hpairs_bs k hk (hpairs_len ▸ hk)) hascii hfit hargv_bnd hctx_argv (by omega) (by omega)
    (fun hnone pa' sa' rb' hpa' hsa' hr0 => by
      dsimp only [cliMainPost]; rw [hnone]; apply exI (x := pa'); apply exI (x := sa')
      exact pure_sepConj_intro_left ⟨by unfold mainValidPhys; omega, by unfold mainValidSlots; omega, hr0⟩ (by sep_cancel))
    (fun peerName peerDev hsome cstrBufPtr strBufPtr strCap pa1 sa1 rb550 hpa1 hsa1 hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5 => ?_)) (by dsimp only [ctx']; sep_perm)
  refine reaches_perm (main_post_parse_to_7ac deps' v (rb0 := rb0) (rb550 := rb550) (cstrBufPtr := cstrBufPtr) (strBufPtr := strBufPtr)
    (strCap := strCap) (pa0 := pa1) (sa0 := sa1) (peerName := peerName) (origStdin := origStdin) (peerDev := peerDev)
    (entries := entries) (rawCoins? := rawCoins?) (pairs := pairs) (rest := CliHwStorageInv pl ∗ stdoutStream prevOut ∗ abortOpt)
    (postRes := cliMainPost m re rp rs v entries rawCoins? origStdin prevOut physAvail slotsAvail)
    hsp0_al hsp0_bnd hne hn_le (by omega) (by omega) hcoins_ent hs5 h29_5 h19_5 h20_5 h23_5 h24_5 hsm5
    (fun hbad pa' sa' rb' hpa' hsa' hr0 => by
      have hncap : ¬ ((rawCoins?.getD []).length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true) := by
        rintro ⟨hc, hw⟩; rcases hbad with hnc | hnw; exact hnc hc; rw [hw] at hnw; cases hnw
      dsimp only [cliMainPost]; rw [hsome]; simp only [hncap, ↓reduceDIte]; apply exI (x := pa'); apply exI (x := sa'); apply exI (x := stdioOpenTok)
      exact pure_sepConj_intro_left ⟨by unfold mainValidPhys; omega, by unfold mainValidSlots; omega, hr0⟩ (by unfold openatCap; sep_cancel))
    (fun hcf hwin hvs hgt pa' sa' cPtr rb' hpa' hsa' hr0 => by
      have hcap : (rawCoins?.getD []).length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true := ⟨hcf, hwin⟩
      have hover : validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length := ⟨hvs, hgt⟩
      dsimp only [cliMainPost]; rw [hsome]; simp only [hcap, hover]; apply exI (x := pa'); apply exI (x := sa'); apply exI (x := cPtr); apply exI (x := stdioOpenTok)
      exact pure_sepConj_intro_left ⟨by unfold mainValidPhys; omega, by unfold mainValidSlots; omega, hr0⟩ (by unfold openatCap; sep_cancel))
    (fun hcf hwin hnover inCap pa2 sa2 inPtr cPtr w40 w48 w58 rb7ac hic hpa2 hsa2 hs7 a0 a1 a2 a3 a4 a19 a20 a22 a23 a24 a29 hsm7 => ?_)) (by sep_perm)
  have hp_eff := effInput_cost_le rp v origStdin hwin; have hs_eff := effInput_cost_le rs v origStdin hwin
  obtain ⟨hdom, hcom_all⟩ := hrun_pre peerName peerDev hsome hcf hwin hnover
  have habort_eq : abortOpt = (if (re entries (v.toCallVal peerName peerDev) {} (validEffInput v origStdin) (rawCoins?.getD [])).isPanic then abortTidEnv else emp) := by
    dsimp only [abortOpt]; rw [hsome]; by_cases hp : (re entries (v.toCallVal peerName peerDev) {} (validEffInput v origStdin) (rawCoins?.getD [])).isPanic = true <;> simp [hcf, hwin, hnover, hp]
  refine reaches_perm (main_run_and_commit_at_7ac deps' (rb0 := rb0) (rb7ac := rb7ac) (cstrBufPtr := cstrBufPtr) (inPtr := inPtr) (cPtr := cPtr)
    (w40 := w40) (w48 := w48) (w58 := w58) (inCap := inCap) (pa2 := pa2) (sa2 := sa2) (call := v.toCallVal peerName peerDev)
    (inp := validEffInput v origStdin) (coinsBs := rawCoins?.getD []) (prevOut := prevOut) habort (entries := entries) (pairs := pairs) (rest := emp)
    (postRes := cliMainPost m re rp rs v entries rawCoins? origStdin prevOut physAvail slotsAvail)
    hsp0_al hsp0_bnd hne hn_le hic hdom (by omega) (by omega) hcom_all hs7 a0 a1 a2 a3 a4 a19 a20 a22 a23 a24 a29 hsm7
    (fun herr_re pa' sa' np' tp' rb' hpa' hsa' hr0 => by
      have hcap : (rawCoins?.getD []).length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true := ⟨hcf, hwin⟩
      dsimp only [cliMainPost]; rw [hsome]; simp only [hcap, hnover, ↓reduceIte]; rw [herr_re]; apply exI (x := pa'); apply exI (x := sa'); apply exI (x := np'); apply exI (x := tp'); apply exI (x := stdioOpenTok)
      exact pure_sepConj_intro_left ⟨by unfold mainValidPhys; omega, by unfold mainValidSlots; omega, hr0⟩ (by unfold openatCap; sep_cancel))
    (fun st' out hok_re pa' sa' np' tp' rb' hpa' hsa' hr0 => by
      have hcap : (rawCoins?.getD []).length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true := ⟨hcf, hwin⟩
      dsimp only [cliMainPost]; rw [hsome]; simp only [hcap, hnover, ↓reduceIte]; rw [hok_re]; apply exI (x := pa'); apply exI (x := sa'); apply exI (x := np'); apply exI (x := tp'); apply exI (x := stdioOpenTok)
      exact pure_sepConj_intro_left ⟨by unfold mainValidPhys; omega, by unfold mainValidSlots; omega, hr0⟩ (by unfold openatCap; sep_cancel))) (by rw [habort_eq]; sep_perm)

/-- `pl.symAddr cliMainSym` (`"main"`) satisfies `cliMainSpec` on valid `init`/`send`/`recv` command lines (`0-sorry`). -/
theorem cli_exec_main_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {rd re rp rs rstk abortRunEnv abortTidEnv} (deps : MainCalleeDeps onExit pl ctx m (BoundedRunDom rd) re rp rs rstk abortRunEnv)
    (argv0Ptr : BitVec 64) (v : ValidCliArgv) (pairs : List (BitVec 64 × List (BitVec 8))) (entries : FsPath → Option FsEntry)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut : List (BitVec 8))
    (habort : abortTidEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr cliMainSym) ctx (cliMainSpec m rd re rp rs rstk abortTidEnv argv0Ptr v pairs entries rawCoins? origStdin prevOut physAvail slotsAvail) := by
  unfold cliMainSym; rw [deps.placement.cli.sym_main]; exact cli_exec_main_atom_ok deps argv0Ptr v pairs entries rawCoins? origStdin prevOut habort physAvail slotsAvail

/-- `pl.symAddr cliMainSym` (`"main"`) satisfies `cliMainMalformedSpec` on malformed command lines (`ArgvShapeOk args = false`, `0-sorry`). -/
theorem cli_exec_main_malformed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    (argv0Ptr : BitVec 64) (args : List String) (pairs : List (BitVec 64 × List (BitVec 8))) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr cliMainSym) ctx (cliMainMalformedSpec m rstk argv0Ptr args pairs physAvail slotsAvail) := by
  unfold cliMainSym; rw [deps.placement.cli.sym_main]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al; dsimp only [cliMainMalformedSpec]
  apply Reaches.assert_pure (φ := mainStackNeed m rstk ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp0_bnd
  refine reaches_pure_4th fun ⟨hx0, hx1, hpairs_len, hpairs_bs, hascii, hfit, hmal, hargv_bnd, hphys, hslots⟩ => ?_
  let ctx' : SepProp := ctx ∗ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs; have deps' : MainCalleeDeps onExit pl ctx' m rd re rp rs rstk abortEnv := mainCalleeDeps_mono_ctx (sepConj_elim_left _ _) deps
  refine reaches_perm (main_parse_malformed_ok deps' (rb0 := rb0) (argv0Ptr := argv0Ptr) (args := args) (pairs := pairs)
    (physAvail := physAvail) (slotsAvail := slotsAvail) (rest := emp) (postRes := (cliMainMalformedSpec m rstk argv0Ptr args pairs physAvail slotsAvail).post rb0)
    hsp0_al hsp0_bnd hx0 hx1 hpairs_len (fun k hk => hpairs_bs k hk (hpairs_len ▸ hk)) hascii hfit hmal hargv_bnd (sepConj_elim_right _ _) hphys hslots
    (fun pa' sa' rb' hpa' hsa' hr0 => by
      dsimp only [cliMainMalformedSpec]; apply exI (x := pa'); apply exI (x := sa')
      exact pure_sepConj_intro_left ⟨hpa', hsa', hr0⟩ (by sep_cancel))) (by dsimp only [ctx']; sep_perm)

end LibsignalBinary.Proofs.Cli.MainExecMain4
