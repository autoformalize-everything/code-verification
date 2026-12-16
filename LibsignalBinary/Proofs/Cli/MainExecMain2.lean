/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.IoBase
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1

/-!
# `libsignal-cli` `main` Error Epilogues, `read_file("coins")`, & `send`/`recv` I/O (`Cli.MainExecMain2`)

Proves `parsedCallPost5c8_congr`, `parsed_call_send_iff`, `main_cleanup_at_624`,
`main_send_over1m_at_610`, `readFileCoinsSpec` (`read_file_coins_sym_ok`), and `step_568_send_recv`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain2

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  CalleeSavedPreserved Reaches Dfrac ValidRelFilePath cStringOfBytes emp ptsTo ptsToU64 ptsToUninit
  regsOwn fdCredit fsEntries stdinStream pers_dup pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepExists_elim sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap openatCap_intro)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliCallVal)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtx CliMainDataCtxPart2 CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_mainCore)
open LibsignalBinary.Proofs.Cli.Io (read_stdin_sym_ok readStdinSpec_frameX16 readStdinSpec_frameX30
  read_file_missing_sym_ok readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
  read_file_existing_sym_ok readFileExistingSpec_frameX16 readFileExistingSpec_frameX30)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf
  readSavedFrame reaches_inspect_regs reaches_bupd_focus reaches_extract_pure
  reaches_dealloc_vec_buf rustVecU8Buf_zero_pure out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes MainCalleeDeps MainSimdPreserved mainStackNeed)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (MainCstrBufOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (rodata_extract)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (ofNat64_eq_zero reaches_perm reaches_materialize_u64
  CleanupCallAt660 main_cleanup_parsed_at_660 ParsedCallPost5c8)
open LibsignalBinary.Generated.Cli (mainAtom lanon_003f00a79e91920624d59726495b7b90_97Atom)

attribute [local simp]
  readStdinSpec_frameX16 readStdinSpec_frameX30
  readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

private theorem cmn_sub1_two_false {cap : Nat} (h1 : 1 ≤ cap) (hc : cap < 2 ^ 63) :
    ¬ (18446744073709551614 ≤ (BitVec.ofNat 64 cap - 1#64).toNat) := by
  have hle : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 cap := by
    rw [BitVec.le_def]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
    omega
  rw [BitVec.toNat_sub_of_le hle]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
  omega

/-! ## 1. `ParsedCallPost5c8` Helpers & Error Epilogues (`+0x624`, `+0x610`) -/

theorem parsedCallPost5c8_congr {block : BitVec 64 → Nat → SepProp} {spF : BitVec 64}
    {r1 r2 : MachineRegs} {call : CliCallVal}
    (h20 : r1.x20 = r2.x20) (h21 : r1.x21 = r2.x21) (h22 : r1.x22 = r2.x22)
    (h25 : r1.x25 = r2.x25) (h26 : r1.x26 = r2.x26) :
    ParsedCallPost5c8 block spF r1 call = ParsedCallPost5c8 block spF r2 call := by
  cases call <;> simp only [ParsedCallPost5c8, h20, h21, h22, h25, h26]

theorem parsed_call_send_iff {block : BitVec 64 → Nat → SepProp} {spF : BitVec 64}
    {rb : MachineRegs} {call : CliCallVal} :
    ParsedCallPost5c8 block spF rb call ⊢
      ⌜rb.x25 = 0x8000000000000002#64 ↔ ∃ pn pd, call = .send pn pd⌝ ∗
        ParsedCallPost5c8 block spF rb call := by
  cases call with
  | keygen _ _ _ => unfold ParsedCallPost5c8; exact AtomSep.false_elim _
  | init peerName peerDev bundleBs =>
    unfold ParsedCallPost5c8
    apply sepExists_elim; intro nc; apply sepExists_elim; intro bc
    apply sepExists_elim; intro np; apply sepExists_elim; intro bp; apply sepExists_elim; intro dw
    apply pure_sepConj_elim_left; intro hp
    have hne : rb.x25 ≠ 0x8000000000000002#64 := by
      rw [hp.2.2.2.2.2.2.1]; intro heq; have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hp.2.1; omega),
          show (0x8000000000000002#64 : BitVec 64).toNat = 2 ^ 63 + 2 from rfl] at htn
      have := hp.2.1; omega
    refine pure_sepConj_intro_left ⟨fun h => absurd h hne, fun ⟨_, _, hc⟩ => by cases hc⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ bc)
    refine Entails.trans ?_ (sepExists_intro _ np); refine Entails.trans ?_ (sepExists_intro _ bp)
    refine Entails.trans ?_ (sepExists_intro _ dw); exact pure_sepConj_intro_left hp Entails.rfl
  | send peerName peerDev =>
    unfold ParsedCallPost5c8
    apply sepExists_elim; intro nc; apply sepExists_elim; intro np; apply sepExists_elim; intro dw
    apply pure_sepConj_elim_left; intro hp
    refine pure_sepConj_intro_left ⟨fun _ => ⟨peerName, peerDev, rfl⟩, fun _ => hp.2.2.2.2⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ np)
    refine Entails.trans ?_ (sepExists_intro _ dw); exact pure_sepConj_intro_left hp Entails.rfl
  | recv peerName peerDev =>
    unfold ParsedCallPost5c8
    apply sepExists_elim; intro nc; apply sepExists_elim; intro np; apply sepExists_elim; intro dw
    apply pure_sepConj_elim_left; intro hp
    have hne : rb.x25 ≠ 0x8000000000000002#64 := by rw [hp.2.2.2.2]; decide
    refine pure_sepConj_intro_left ⟨fun h => absurd h hne, fun ⟨_, _, hc⟩ => by cases hc⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ np)
    refine Entails.trans ?_ (sepExists_intro _ dw); exact pure_sepConj_intro_left hp Entails.rfl

private theorem reaches_pack_cleanup660 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (spF w40 w50 w58 : BitVec 64)
    (hperm : P ⊢ (ptsToUninit spF 64 ∗ ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 w50) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
      ptsToUninit (spF + 0x60#64) 1056) ∗ Frame)
    (hcont : Reaches onExit pc ((ptsToUninit spF 72 ∗ ptsToUninit (spF + 0x50#64) 1072) ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb : (ptsToUninit spF 64 ∗ ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 w50) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
      ptsToUninit (spF + 0x60#64) 1056) ⊢ |==> (ptsToUninit spF 72 ∗ ptsToUninit (spF + 0x50#64) 1072) := by
    rw [AtomSep.ptsToUninit_add (addr := spF) (m := 64) (n := 8) (by decide),
        AtomSep.ptsToUninit_add (addr := spF + 0x50#64) (m := 8) (n := 1064) (by decide),
        show (spF + 0x50#64) + 8#64 = spF + 0x58#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 1056) (by decide),
        show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by rw [BitVec.add_assoc]; rfl]
    change _ ⊢ |==> ((ptsToUninit spF 64 ∗ ptsToUninit (spF + 0x40#64) (leBytes64 w40).length) ∗
      (ptsToUninit (spF + 0x50#64) (leBytes64 w50).length ∗
        (ptsToUninit (spF + 0x58#64) (leBytes64 w58).length ∗ ptsToUninit (spF + 0x60#64) 1056)))
    sep_frame
  exact reaches_bupd_focus hb hperm Entails.rfl hcont

private theorem parsedCallPost5c8_open (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (rb : MachineRegs) (call : CliCallVal) :
    ParsedCallPost5c8 block spF rb call ⊢
      ∃ₛ (w40 w58 : BitVec 64),
        ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
        (∀ₛ rbG : MachineRegs,
          ⌜rbG.x20 = rb.x20 ∧ rbG.x21 = rb.x21 ∧ rbG.x22 = w58 ∧ rbG.x25 = rb.x25 ∧ rbG.x27 = rb.x22⌝ -∗
            CleanupCallAt660 block spF rbG) := by
  have hsr : ∀ (peerName : List (BitVec 8)) (tag : BitVec 64) (htag : tag = 2#64 ∨ tag = 3#64)
      (nameCap : Nat) (namePtr devWord : BitVec 64), nameCap < 2 ^ 63 → rb.x20 = tag → rb.x22 = namePtr →
      (ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
        ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
        VecHeapOwn block nameCap namePtr peerName) ⊢
      ∃ₛ (w40 w58 : BitVec 64),
        ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
        (∀ₛ rbG : MachineRegs,
          ⌜rbG.x20 = rb.x20 ∧ rbG.x21 = rb.x21 ∧ rbG.x22 = w58 ∧ rbG.x25 = rb.x25 ∧ rbG.x27 = rb.x22⌝ -∗
            CleanupCallAt660 block spF rbG) := by
    intro peerName tag htag nameCap namePtr devWord hnc63 hx20 hx22
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 peerName.length))
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 nameCap))
    refine Entails.trans (Q := ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
      (ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ VecHeapOwn block nameCap namePtr peerName)) (by sep_perm) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.sepForall_intro fun rbG => AtomSep.sepImp_intro ?_))
    rw [AtomSep.sepConj_comm]
    refine pure_sepConj_elim_left fun ⟨g20, _, g22, _, g27⟩ => ?_
    unfold CleanupCallAt660; refine Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ nameCap); refine Entails.trans ?_ (sepExists_intro _ namePtr)
    refine Entails.trans ?_ (sepExists_intro _ devWord); refine Entails.trans ?_ (sepExists_intro _ peerName)
    exact pure_sepConj_intro_left ⟨hnc63, (g20.trans hx20) ▸ htag, g22, g27.trans hx22⟩ Entails.rfl
  cases call with
  | keygen _ _ _ => unfold ParsedCallPost5c8; exact AtomSep.false_elim _
  | init peerName peerDev bundleBs =>
    unfold ParsedCallPost5c8
    apply sepExists_elim; intro nameCap; apply sepExists_elim; intro bundleCap
    apply sepExists_elim; intro namePtr; apply sepExists_elim; intro bundlePtr; apply sepExists_elim; intro devWord
    apply pure_sepConj_elim_left; intro ⟨_, hnc63, hbc63, hx20, hx21, _, hx25, _⟩
    refine Entails.trans ?_ (sepExists_intro _ devWord); refine Entails.trans ?_ (sepExists_intro _ namePtr)
    refine Entails.trans (Q := ptsTo (spF + 0x40#64) .full (leBytes64 devWord) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 namePtr) ∗
      (ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bundleCap)) ∗
        VecHeapOwn block nameCap namePtr peerName ∗ VecHeapOwn block bundleCap bundlePtr bundleBs)) (by sep_perm) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.sepForall_intro fun rbG => AtomSep.sepImp_intro ?_))
    rw [AtomSep.sepConj_comm]
    refine pure_sepConj_elim_left fun ⟨g20, g21, g22, g25, _⟩ => ?_
    unfold CleanupCallAt660; refine Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine Entails.trans ?_ (sepExists_intro _ nameCap); refine Entails.trans ?_ (sepExists_intro _ bundleCap)
    refine Entails.trans ?_ (sepExists_intro _ namePtr); refine Entails.trans ?_ (sepExists_intro _ bundlePtr)
    refine Entails.trans ?_ (sepExists_intro _ peerName); refine Entails.trans ?_ (sepExists_intro _ bundleBs)
    exact pure_sepConj_intro_left ⟨hnc63, hbc63, g20.trans hx20, g21.trans hx21, g22, g25.trans hx25⟩ Entails.rfl
  | send peerName peerDev =>
    unfold ParsedCallPost5c8; apply sepExists_elim; intro nc; apply sepExists_elim; intro np; apply sepExists_elim; intro dw
    exact pure_sepConj_elim_left fun ⟨_, hnc, h20, h22, _⟩ => hsr peerName 2#64 (.inl rfl) nc np dw hnc h20 h22
  | recv peerName peerDev =>
    unfold ParsedCallPost5c8; apply sepExists_elim; intro nc; apply sepExists_elim; intro np; apply sepExists_elim; intro dw
    exact pure_sepConj_elim_left fun ⟨_, hnc, h20, h22, _⟩ => hsr peerName 3#64 (.inr rfl) nc np dw hnc h20 h22

private theorem apply_cleanup_wand {block : BitVec 64 → Nat → SepProp} {spF w58 : BitVec 64}
    {rb rbG : MachineRegs}
    (hg : rbG.x20 = rb.x20 ∧ rbG.x21 = rb.x21 ∧ rbG.x22 = w58 ∧ rbG.x25 = rb.x25 ∧ rbG.x27 = rb.x22) :
    (∀ₛ r : MachineRegs,
      ⌜r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧ r.x22 = w58 ∧ r.x25 = rb.x25 ∧ r.x27 = rb.x22⌝ -∗
        CleanupCallAt660 block spF r) ⊢ CleanupCallAt660 block spF rbG := by
  refine Entails.trans (AtomSep.sepForall_elim _ rbG) ?_
  rw [← AtomSep.sepConj_emp (_ -∗ _)]
  exact Entails.trans (sepConj_mono Entails.rfl (AtomSep.pure_intro hg)) (AtomSep.sepImp_mp _ _)

set_option maxHeartbeats 400000 in
/-- Executes `mainAtom + 0x624` (over-cap `"coins"` or `stdin` cleanup returning exit `2`). -/
theorem main_cleanup_at_624 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr stdinSlot : BitVec 64} {call : CliCallVal}
    {pairs : List (BitVec 64 × List (BitVec 8))} {pa sa : Nat}
    {coinsBuf stdinBuf rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (hsimd : MainSimdPreserved rb0 rb)
    (hx1_cases : (rb.x1 = -1#64 ∧ coinsBuf = emp) ∨
      ∃ (cCap : Nat) (cPtr : BitVec 64) (cBs : List (BitVec 8)),
        cCap < 2 ^ 63 ∧ rb.x1 = BitVec.ofNat 64 cCap ∧ rb.x0 = cPtr ∧
        coinsBuf = RustVecU8Buf m.Block cCap cPtr cBs)
    (hx23_cases : (rb.x23 = -1#64 ∧ stdinBuf = emp) ∨
      ∃ (inCap : Nat) (inBs : List (BitVec 8)),
        inCap < 2 ^ 63 ∧ rb.x23 = BitVec.ofNat 64 inCap ∧
        stdinBuf = RustVecU8Buf m.Block inCap stdinSlot inBs)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs),
      pa ≤ pa' → rb'.x0 = 2#64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x624#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinSlot) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
        ParsedCallPost5c8 m.Block (rb0.sp - 1248#64) rb call ∗
        coinsBuf ∗ stdinBuf ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hven_634 := deps.placement.hrm.no_veneers mainAtom.id 0x634
  have hven_65c := deps.placement.hrm.no_veneers mainAtom.id 0x65c
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  refine reaches_ent1 (parsedCallPost5c8_open m.Block (rb0.sp - 1248#64) rb call) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w40, w58⟩
  have h638 : ∀ (rbC : MachineRegs),
      rbC.sp = rb0.sp - 1248#64 → rbC.x19 = cstrBufPtr → rbC.x20 = rb.x20 → rbC.x21 = rb.x21 →
      rbC.x22 = rb.x22 → rbC.x23 = rb.x23 → rbC.x24 = BitVec.ofNat 64 pairs.length →
      rbC.x25 = rb.x25 → MainSimdPreserved rb0 rbC →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x638#64)
        (ctx ∗ regsOwn rbC ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 w40) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinSlot) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 w58) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
          (∀ₛ r : MachineRegs, ⌜r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧ r.x22 = w58 ∧ r.x25 = rb.x25 ∧ r.x27 = rb.x22⌝ -∗
            CleanupCallAt660 m.Block (rb0.sp - 1248#64) r) ∗
          stdinBuf ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
    intro rbC hsC h19C h20C h21C h22C h23C h24C h25C hsmC
    have h660 : ∀ (rbG : MachineRegs),
        rbG.sp = rb0.sp - 1248#64 → rbG.x19 = cstrBufPtr → rbG.x20 = rb.x20 → rbG.x21 = rb.x21 →
        rbG.x22 = w58 → rbG.x24 = BitVec.ofNat 64 pairs.length → rbG.x25 = rb.x25 →
        rbG.x26.truncate 32 = 2#32 → rbG.x27 = rb.x22 → MainSimdPreserved rb0 rbG →
        Reaches onExit (pl.atomAddr mainAtom.id + 0x660#64)
          (ctx ∗ regsOwn rbG ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 w40) ∗
            ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinSlot) ∗
            ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 w58) ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
            (∀ₛ r : MachineRegs, ⌜r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧ r.x22 = w58 ∧ r.x25 = rb.x25 ∧ r.x27 = rb.x22⌝ -∗
              CleanupCallAt660 m.Block (rb0.sp - 1248#64) r) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
      intro rbG hsG h19G h20G h21G h22G h24G h25G h26G h27G hsmG
      refine reaches_ent1 (apply_cleanup_wand ⟨h20G, h21G, h22G, h25G, h27G⟩) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_pack_cleanup660 (rb0.sp - 1248#64) w40 stdinSlot w58 (by sep_frame; exact Entails.rfl) ?_
      exact reaches_perm (main_cleanup_parsed_at_660 (rb := rbG) (cstrBufPtr := cstrBufPtr) (exitCode32 := 2#32)
        (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hne hn_le hsG h19G h24G h26G hsmG hpost) (by sep_perm)
    rcases hx23_cases with ⟨hx23, hsb⟩ | ⟨inCap, inBs, hinc63, hx23, hsb⟩
    · subst hsb; rw [AtomSep.emp_sepConj]
      have heq : rbC = { rbC with sp := rb0.sp - 1248#64, x23 := -1#64 } := by
        cases rbC; dsimp only at hsC h23C hx23 ⊢; rw [hsC, h23C, hx23]
      rw [show regsOwn rbC = regsOwn _ from congrArg regsOwn heq]; clear heq
      sym_steps 5; sym_branch hbr_hs
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbG hrbG => ?_
      exact reaches_perm (h660 rbG (by rw [hrbG]) (by rw [hrbG]; exact h19C) (by rw [hrbG]; exact h20C)
        (by rw [hrbG]; exact h21C) (by rw [hrbG]) (by rw [hrbG]; exact h24C) (by rw [hrbG]; exact h25C)
        (by rw [hrbG]; rfl) (by rw [hrbG]; exact h22C) (by rw [hrbG]; exact hsmC)) (by sep_perm)
    · subst hsb
      have heq : rbC = { rbC with sp := rb0.sp - 1248#64, x23 := BitVec.ofNat 64 inCap } := by
        cases rbC; dsimp only at hsC h23C hx23 ⊢; rw [hsC, h23C, hx23]
      rw [show regsOwn rbC = regsOwn _ from congrArg regsOwn heq]; clear heq
      by_cases hic0 : inCap = 0
      · subst hic0
        refine reaches_extract_pure (by sep_frame; exact Entails.rfl) (rustVecU8Buf_zero_pure m.Block stdinSlot inBs) fun _ => ?_
        sym_steps 5; sym_branch hbr_hs
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbG hrbG => ?_
        exact reaches_perm (h660 rbG (by rw [hrbG]) (by rw [hrbG]; exact h19C) (by rw [hrbG]; exact h20C)
          (by rw [hrbG]; exact h21C) (by rw [hrbG]) (by rw [hrbG]; exact h24C) (by rw [hrbG]; exact h25C)
          (by rw [hrbG]; rfl) (by rw [hrbG]; exact h22C) (by rw [hrbG]; exact hsmC)) (by sep_perm)
      · sym_steps 5; sym_branch hbr_hs
        · simp only [decide_eq_true_eq] at hbr_hs; exact absurd hbr_hs (cmn_sub1_two_false (by omega) hinc63)
        · refine reaches_dealloc_vec_buf hic0 (by sep_frame; exact Entails.rfl) fun hin_nz => ?_
          sym_steps 3
          sym_call (dealloc_no_refund_in_runtime_ctx m stdinSlot inCap pa sa deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
          have hsm_fr := mainSimdPreserved_step hsmC hcs
          refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbG hrbG => ?_
          exact reaches_perm (h660 rbG (by rw [hrbG]) (by rw [hrbG]; exact h19C) (by rw [hrbG]; exact h20C)
            (by rw [hrbG]; exact h21C) (by rw [hrbG]) (by rw [hrbG]; exact h24C) (by rw [hrbG]; exact h25C)
            (by rw [hrbG]; rfl) (by rw [hrbG]; exact h22C) (by rw [hrbG]; exact hsm_fr)) (by sep_perm)
  rcases hx1_cases with ⟨hx1, hcb⟩ | ⟨cCap, cPtr, cBs, hcc63, hx1, hx0, hcb⟩
  · subst hcb
    have heq : rb = { rb with sp := rb0.sp - 1248#64, x1 := -1#64 } := by
      cases rb; dsimp only at hsp hx1 ⊢; subst hsp hx1; rfl
    rw [show regsOwn rb = regsOwn _ from congrArg regsOwn heq]; clear heq
    sym_steps 2; sym_branch hbr_hs1
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbC hrbC => ?_
    exact reaches_perm (h638 rbC (by rw [hrbC]) (by rw [hrbC]; exact h19) (by rw [hrbC]) (by rw [hrbC])
      (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; exact h24) (by rw [hrbC]) (by rw [hrbC]; exact hsimd)) (by sep_perm)
  · subst hcb
    have heq : rb = { rb with sp := rb0.sp - 1248#64, x0 := cPtr, x1 := BitVec.ofNat 64 cCap } := by
      cases rb; dsimp only at hsp hx0 hx1 ⊢; subst hsp hx0 hx1; rfl
    rw [show regsOwn rb = regsOwn _ from congrArg regsOwn heq]; clear heq
    by_cases hcc0 : cCap = 0
    · subst hcc0
      refine reaches_extract_pure (by sep_frame; exact Entails.rfl) (rustVecU8Buf_zero_pure m.Block cPtr cBs) fun _ => ?_
      sym_steps 2; sym_branch hbr_hs1
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbC hrbC => ?_
      exact reaches_perm (h638 rbC (by rw [hrbC]) (by rw [hrbC]; exact h19) (by rw [hrbC]) (by rw [hrbC])
        (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; exact h24) (by rw [hrbC]) (by rw [hrbC]; exact hsimd)) (by sep_perm)
    · sym_steps 2; sym_branch hbr_hs1
      · simp only [decide_eq_true_eq] at hbr_hs1; exact absurd hbr_hs1 (cmn_sub1_two_false (by omega) hcc63)
      · refine reaches_dealloc_vec_buf hcc0 (by sep_frame; exact Entails.rfl) fun hc_nz => ?_
        sym_steps 1
        sym_call (dealloc_no_refund_in_runtime_ctx m cPtr cCap pa sa deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
        have hsm_fr := mainSimdPreserved_step hsimd hcs
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbC hrbC => ?_
        exact reaches_perm (h638 rbC (by rw [hrbC]) (by rw [hrbC]; exact h19) (by rw [hrbC]) (by rw [hrbC])
          (by rw [hrbC]) (by rw [hrbC]) (by rw [hrbC]; exact h24) (by rw [hrbC]) (by rw [hrbC]; exact hsm_fr)) (by sep_perm)

/-- Executes `mainAtom + 0x610` (`.send` `> 1_000_000` B cleanup returning exit `1`). -/
theorem main_send_over1m_at_610 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr namePtr devWord stdinPtr : BitVec 64}
    {nameCap stdinCap pa sa : Nat} {peerName stdinBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × List (BitVec 8))} {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048)
    (hnc63 : nameCap < 2 ^ 63) (hinc63 : stdinCap < 2 ^ 63)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr) (h20 : rb.x20 = 2#64)
    (h22 : rb.x22 = namePtr) (h23 : rb.x23 = BitVec.ofNat 64 stdinCap)
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (hsimd : MainSimdPreserved rb0 rb)
    (hpost : ∀ (pa' : Nat) (rb' : MachineRegs), pa ≤ pa' → rb'.x0 = 1#64 → (m.Heap pa' sa ∗ rest) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x610#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ ptsToUninit (rb0.sp - 1248#64) 64 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 devWord) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinPtr) ∗
        ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
        VecHeapOwn m.Block nameCap namePtr peerName ∗ RustVecU8Buf m.Block stdinCap stdinPtr stdinBs ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hven_65c := deps.placement.hrm.no_veneers mainAtom.id 0x65c
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  let rb_in : MachineRegs := { rb with
    sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := 2#64, x22 := namePtr,
    x23 := BitVec.ofNat 64 stdinCap, x24 := BitVec.ofNat 64 pairs.length }
  have heq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h19 h20 h22 h23 h24 ⊢; rw [hsp, h19, h20, h22, h23, h24]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn heq]; clear heq
  have h660_send : ∀ (rbG : MachineRegs),
      rbG.sp = rb0.sp - 1248#64 → rbG.x19 = cstrBufPtr → rbG.x20 = 2#64 →
      rbG.x22 = BitVec.ofNat 64 nameCap → rbG.x24 = BitVec.ofNat 64 pairs.length →
      rbG.x26.truncate 32 = 1#32 → rbG.x27 = namePtr → MainSimdPreserved rb0 rbG →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x660#64)
        (ctx ∗ regsOwn rbG ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ ptsToUninit (rb0.sp - 1248#64) 64 ∗
          ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 devWord) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 stdinPtr) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
          VecHeapOwn m.Block nameCap namePtr peerName ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa sa ∗ rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
    intro rbG hsG h19G h20G h22G h24G h26G h27G hsmG
    have hcl : (ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 devWord) ∗
        VecHeapOwn m.Block nameCap namePtr peerName) ⊢ CleanupCallAt660 m.Block (rb0.sp - 1248#64) rbG := by
      unfold CleanupCallAt660; refine Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
      refine Entails.trans ?_ (sepExists_intro _ nameCap); refine Entails.trans ?_ (sepExists_intro _ namePtr)
      refine Entails.trans ?_ (sepExists_intro _ devWord); refine Entails.trans ?_ (sepExists_intro _ peerName)
      exact pure_sepConj_intro_left ⟨hnc63, .inl h20G, h22G, h27G⟩ Entails.rfl
    refine reaches_ent1 hcl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_pack_cleanup660 (rb0.sp - 1248#64) (BitVec.ofNat 64 peerName.length) stdinPtr
      (BitVec.ofNat 64 nameCap) (by sep_frame; exact Entails.rfl) ?_
    exact reaches_perm (main_cleanup_parsed_at_660 (rb := rbG) (cstrBufPtr := cstrBufPtr) (exitCode32 := 1#32)
      (pa := pa) (sa := sa) (rest := rest) deps hsp0_al hsp0_bnd hne hn_le hsG h19G h24G h26G hsmG hpost) (by sep_perm)
  sym_steps 3; sym_branch hbr_in
  · have hic_ne : stdinCap ≠ 0 := fun h0 => by subst h0; simp at hbr_in
    refine reaches_dealloc_vec_buf hic_ne (by sep_frame; exact Entails.rfl) fun hin_nz => ?_
    sym_steps 3
    sym_call (dealloc_no_refund_in_runtime_ctx m stdinPtr stdinCap pa sa deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
    have hsm_fr := mainSimdPreserved_step hsimd hcs
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbG hrbG => ?_
    exact reaches_perm (h660_send rbG (by rw [hrbG]) (by rw [hrbG]) (by rw [hrbG]) (by rw [hrbG])
      (by rw [hrbG]) (by rw [hrbG]; rfl) (by rw [hrbG]) (by rw [hrbG]; exact hsm_fr)) (by sep_perm)
  · have hz : BitVec.ofNat 64 stdinCap = 0#64 := by simpa using hbr_in
    have hic0 : stdinCap = 0 := ofNat64_eq_zero (by omega) hz; subst hic0
    refine reaches_extract_pure (by sep_frame; exact Entails.rfl) (rustVecU8Buf_zero_pure m.Block stdinPtr stdinBs) fun _ => ?_
    sym_steps 1
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbG hrbG => ?_
    exact reaches_perm (h660_send rbG (by rw [hrbG]) (by rw [hrbG]) (by rw [hrbG]) (by rw [hrbG])
      (by rw [hrbG]) (by rw [hrbG]; rfl) (by rw [hrbG]) (by rw [hrbG]; exact hsimd)) (by sep_perm)

/-! ## 2. Unified `read_file("coins")` Specification & Stack Helpers -/

theorem split_1056_coins (spF : BitVec 64) :
    ptsToUninit (spF + 0x60#64) 1056 =
      (ptsToUninit (spF + 0x60#64) 344 ∗ ptsToUninit (spF + 0x1b8#64) 24 ∗ ptsToUninit (spF + 0x1d0#64) 688) := by
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 344) (n := 712) (by decide),
      show (spF + 0x60#64) + BitVec.ofNat 64 344 = spF + 0x1b8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 24) (n := 688) (by decide),
      show (spF + 0x1b8#64) + BitVec.ofNat 64 24 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl]

theorem reaches_forget_coins24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (spF w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsToUninit (spF + 0x60#64) 344 ∗ ptsTo (spF + 0x1b8#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsTo (spF + 0x1c8#64) .full (leBytes64 w2) ∗ ptsToUninit (spF + 0x1d0#64) 688) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit (spF + 0x60#64) 1056 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb24 := out24_to_uninit (spF + 0x1b8#64) w0 w1 w2
  rw [← ptsToU64_pair_eq] at hperm; dsimp only [ptsToU64] at hb24 hperm
  rw [show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by rw [BitVec.add_assoc]; rfl] at hb24 hperm
  rw [show (spF + 0x1b8#64) + 16#64 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl] at hb24
  refine reaches_bupd_focus hb24 (Entails.trans hperm (by sep_frame; exact Entails.rfl))
    (postTarget := ptsToUninit (spF + 0x60#64) 1056 ∗ Frame) (by rw [split_1056_coins spF]; sep_perm) hcont

/-- Unified `read_file("coins")` `AbiSpec` across missing (`none -> []`) and existing (`some bs`). -/
@[expose] def readFileCoinsSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64) (dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (rawCoins? : Option (List (BitVec 8))) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = 5#64 ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ pathPtr.toNat + 5 ≤ 2 ^ 64 ∧
      entries (normalizePath (cStringOfBytes coinsPathBytes)) = rawCoins?.map FsEntry.file ∧
      IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr .discarded coinsPathBytes ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let coinsBs := rawCoins?.getD []
    openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr .discarded coinsPathBytes ∗
    if coinsBs.length ≤ FILE_CAP then
      ∃ₛ (cap : Nat) (ptr : BitVec 64) (pa1 sa1 : Nat),
        ⌜cap ≤ FILE_CAP ∧ physAvail - IO_CALL_PHYS ≤ pa1 ∧ slotsAvail - IO_CALL_SLOTS ≤ sa1⌝ ∗
        ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full ptr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 coinsBs.length) ∗ RustVecU8Buf m.Block cap ptr coinsBs ∗ m.Heap pa1 sa1
    else
      ∃ₛ (pa1 sa1 : Nat), ⌜physAvail - IO_CALL_PHYS ≤ pa1 ∧ slotsAvail - IO_CALL_SLOTS ≤ sa1⌝ ∗
        ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ m.Heap pa1 sa1

#derive_abi_frames readFileCoinsSpec

theorem read_file_coins_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pathPtr : BitVec 64)
    (dqFs : Dfrac) (entries : FsPath → Option FsEntry) (rawCoins? : Option (List (BitVec 8)))
    (physAvail slotsAvail : Nat) (hpl : IoPlacement pl) (hctx : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileCoinsSpec m sretPtr pathPtr dqFs entries rawCoins? physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [readFileCoinsSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = 5#64 ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ pathPtr.toNat + 5 ≤ 2 ^ 64 ∧
        entries (normalizePath (cStringOfBytes coinsPathBytes)) = rawCoins?.map FsEntry.file ∧
        IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) ∗
        ptsToUninit sretPtr 24 ∗ openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr .discarded coinsPathBytes ∗ m.Heap physAvail slotsAvail))
    (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hx1, hsnz, hsal, hs24, hpb, hent, hp, hs⟩ => ?_)
  have hrel : ValidRelFilePath (cStringOfBytes coinsPathBytes) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases rawCoins? with
  | none =>
    have hmiss := (read_file_missing_sym_ok (onExit := onExit) sretPtr pathPtr dqFs .discarded entries coinsPathBytes
      hpl hctx).frame (m.HeapCore physAvail slotsAvail) rb (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) hsp (Nat.le_add_right _ _)
    dsimp only [AbiSpec.frame, Io.readFileMissingSpec, IoDefs.readFileMissingSpec] at hmiss
    have hpure : rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = BitVec.ofNat 64 coinsPathBytes.length ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ coinsPathBytes.length < 4096 ∧
        0#8 ∉ coinsPathBytes ∧ pathPtr.toNat + coinsPathBytes.length ≤ 2 ^ 64 ∧
        ValidRelFilePath (cStringOfBytes coinsPathBytes) ∧
        entries (normalizePath (cStringOfBytes coinsPathBytes)) = none ∧
        ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none :=
      ⟨hx8, hx0, hx1, hsnz, hsal, hs24, by decide, by decide, hpb, hrel, hent, rfl⟩
    rw [eq_true hpure] at hmiss; simp only [AtomSep.pure_true, AtomSep.emp_sepConj] at hmiss
    refine Reaches.mono_pre (by rw [m.heap_eq_errno_sep physAvail slotsAvail]; sep_perm)
      (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))) hmiss)
    simp only [Option.getD_none, List.length_nil, Nat.zero_le, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ openatCap ∗ fsEntries dqFs entries ∗ ptsTo pathPtr .discarded coinsPathBytes ∗
      (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗ ptsToU64 (sretPtr + 16#64) .full 0#64 ∗
        (VerifiedLibraries.MuslRust.ErrnoOwn ∗ m.HeapCore physAvail slotsAvail))) ?_
    rw [← m.heap_eq_errno_sep physAvail slotsAvail]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    refine Entails.trans ?_ (sepExists_intro _ physAvail); refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine pure_sepConj_intro_left ⟨Nat.zero_le _, Nat.sub_le _ _, Nat.sub_le _ _⟩ ?_
    unfold RustVecU8Buf; simp only [↓reduceIte]
    exact Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (pure_sepConj_intro_left (by decide) Entails.rfl))))
  | some content =>
    have hex := read_file_existing_sym_ok (onExit := onExit) m sretPtr pathPtr dqFs .discarded
      entries coinsPathBytes content physAvail slotsAvail hpl hctx hm rb
      (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) hsp (Nat.le_refl _)
    dsimp only [Io.readFileExistingSpec, IoDefs.readFileExistingSpec] at hex
    have hpure : rb.x8 = sretPtr ∧ rb.x0 = pathPtr ∧ rb.x1 = BitVec.ofNat 64 coinsPathBytes.length ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        coinsPathBytes.length < 4096 ∧ 0#8 ∉ coinsPathBytes ∧ pathPtr.toNat + coinsPathBytes.length ≤ 2 ^ 64 ∧
        ValidRelFilePath (cStringOfBytes coinsPathBytes) ∧
        entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file content) ∧
        ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none ∧
        IO_CALL_PHYS ≤ physAvail ∧ IO_CALL_SLOTS ≤ slotsAvail :=
      ⟨hx8, hx0, hx1, hsnz, hsal, hs24, by decide, by decide, hpb, hrel, hent, rfl, hp, hs⟩
    rw [eq_true hpure] at hex; simp only [AtomSep.pure_true, AtomSep.emp_sepConj] at hex
    exact Reaches.mono_pre (by sep_perm) hex

/-! ## 3. Stack/ROData Helpers & `send`/`recv` I/O Stage (`+0x568 .. +0x5c8`) -/

abbrev CoinsSretPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (rawCoins? : Option (List (BitVec 8))) (pa1 sa1 : Nat) : SepProp :=
  if (rawCoins?.getD []).length ≤ FILE_CAP then
    ∃ₛ (cap : Nat) (ptr : BitVec 64) (pa2 sa2 : Nat),
      ⌜cap ≤ FILE_CAP ∧ pa1 - IO_CALL_PHYS ≤ pa2 ∧ sa1 - IO_CALL_SLOTS ≤ sa2⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full ptr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) ∗
      RustVecU8Buf m.Block cap ptr (rawCoins?.getD []) ∗ m.Heap pa2 sa2
  else
    ∃ₛ (pa2 sa2 : Nat),
      ⌜pa1 - IO_CALL_PHYS ≤ pa2 ∧ sa1 - IO_CALL_SLOTS ≤ sa2⌝ ∗
      ptsToU64 sretPtr .full (-1#64) ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ m.Heap pa2 sa2

theorem ctx_dup {ctx Q1 Q2 : SepProp} [SepPersistent ctx] (h1 : ctx ⊢ Q1) (h2 : ctx ⊢ Q2) :
    ctx ⊢ Q1 ∗ Q2 := by
  conv_lhs => rw [pers_dup ctx]
  exact sepConj_mono h1 h2

theorem ctx_pure_and {ctx : SepProp} [SepPersistent ctx] {P Q : Prop}
    (h1 : ctx ⊢ ⌜P⌝) (h2 : ctx ⊢ ⌜Q⌝) : ctx ⊢ ⌜P ∧ Q⌝ :=
  Entails.trans (ctx_dup h1 h2)
    (pure_sepConj_elim_left fun hp => AtomSep.pure_elim fun hq => AtomSep.pure_intro ⟨hp, hq⟩)

theorem reaches_add_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx Ro Tail : SepProp} [SepPersistent ctx] {rb : MachineRegs} {P : Prop}
    {post : BitVec 64 → SepProp} (hp : ctx ⊢ ⌜P⌝) (hro : ctx ⊢ Ro)
    (hcont : P → Reaches onExit pc (ctx ∗ regsOwn rb ∗ Ro ∗ Tail) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ Tail) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (ctx ∗ regsOwn rb ∗ Ro ∗ Tail))
    (Entails.trans (sepConj_mono_left _ (ctx_dup hp (ctx_dup Entails.rfl hro))) (by sep_perm))
    (Reaches.pure_left hcont)

theorem reaches_join_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (addr p2 w0 w1 : BitVec 64) (hp2 : addr + 8#64 = p2)
    (hperm : P ⊢ (ptsTo addr .full (leBytes64 w0) ∗ ptsTo p2 .full (leBytes64 w1)) ∗ Frame)
    (hcont : Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full (leBytes64 w0 ++ leBytes64 w1) ∗ Frame) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  have hj := ptsToU64_pair_eq addr w0 w1; dsimp only [ptsToU64] at hj; rw [hp2] at hj
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans hperm (by rw [hj]; exact Entails.rfl)))) ?_
  simpa only [AtomSep.sepConj_assoc] using hcont

theorem spF_off_props {spF : BitVec 64} (off sz : Nat)
    (hal : spF.toNat % 16 = 0) (hge : 16384 ≤ spF.toNat) (hbnd : spF.toNat + 1152 ≤ 2 ^ 64)
    (hpos : 1 ≤ sz := by decide) (hoff8 : off % 8 = 0 := by decide) (hsz_le : off + sz ≤ 1152 := by decide) :
    (spF + BitVec.ofNat 64 off) ≠ 0#64 ∧ (spF + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
    (spF + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ho : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  have htn : (spF + BitVec.ofNat 64 off).toNat = spF.toNat + off := by
    rw [BitVec.toNat_add, ho, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h0 => ?_, by omega, by omega⟩
  have hz : (spF + BitVec.ofNat 64 off).toNat = 0 := by rw [h0]; rfl
  omega

theorem split_1056_stdin24 (spF : BitVec 64) :
    ptsToUninit (spF + 0x60#64) 1056 =
      (ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 1032) := by
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 24) (n := 1032) (by decide),
      show (spF + 0x60#64) + BitVec.ofNat 64 24 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl]

theorem reaches_forget_stdin24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp} (spF w0 w1 w2 : BitVec 64)
    (hperm : P ⊢ (ptsTo (spF + 0x60#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsTo (spF + 0x70#64) .full (leBytes64 w2) ∗ ptsToUninit (spF + 0x78#64) 1032) ∗ Frame)
    (hcont : Reaches onExit pc (ptsToUninit (spF + 0x60#64) 1056 ∗ Frame) post) :
    Reaches onExit pc P post := by
  have hb24 := out24_to_uninit (spF + 0x60#64) w0 w1 w2
  rw [← ptsToU64_pair_eq] at hperm; dsimp only [ptsToU64] at hb24 hperm
  rw [show (spF + 0x60#64) + 8#64 = spF + 0x68#64 by rw [BitVec.add_assoc]; rfl] at hb24 hperm
  rw [show (spF + 0x60#64) + 16#64 = spF + 0x70#64 by rw [BitVec.add_assoc]; rfl] at hb24
  refine reaches_bupd_focus hb24 (Entails.trans hperm (by sep_frame; exact Entails.rfl))
    (postTarget := ptsToUninit (spF + 0x60#64) 1056 ∗ Frame)
    (by rw [split_1056_stdin24 spF]; sep_perm) hcont

set_option maxHeartbeats 400000 in
theorem step_568_send_recv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr namePtr devWord tag x25Val : BitVec 64}
    {nameCap pairsLen pa0 sa0 : Nat} {peerName origStdin : List (BitVec 8)}
    {entries : FsPath → Option FsEntry} {rawCoins? : Option (List (BitVec 8))}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (htag : (tag = 2#64 ∧ x25Val = 0x8000000000000002#64) ∨ (tag = 3#64 ∧ x25Val = 0x8000000000000003#64))
    (hphys : 2 * IO_CALL_PHYS ≤ pa0) (hslots : 2 * IO_CALL_SLOTS ≤ sa0)
    (hcoins_ent : entries (normalizePath (cStringOfBytes coinsPathBytes)) = rawCoins?.map FsEntry.file)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr) (h22 : rb.x22 = namePtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (h25 : rb.x25 = x25Val)
    (h28 : rb.x28 = 0#64) (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ (rb5c8 : MachineRegs) (inPtr : BitVec 64) (pa1 sa1 : Nat) (stdinBuf : SepProp),
      pa0 - IO_CALL_PHYS ≤ pa1 → sa0 - IO_CALL_SLOTS ≤ sa1 →
      rb5c8.sp = rb0.sp - 1248#64 → rb5c8.x19 = cstrBufPtr → rb5c8.x20 = tag →
      rb5c8.x22 = namePtr → rb5c8.x24 = BitVec.ofNat 64 pairsLen → rb5c8.x25 = x25Val →
      rb5c8.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb5c8 →
      (if decide (origStdin.length ≤ STDIN_CAP) = true then
        ∃ inCap : Nat, inCap ≤ STDIN_CAP ∧ rb5c8.x23 = BitVec.ofNat 64 inCap ∧
          rb5c8.x27 = BitVec.ofNat 64 origStdin.length ∧ stdinBuf = RustVecU8Buf m.Block inCap inPtr origStdin
       else rb5c8.x23 = -1#64 ∧ stdinBuf = emp) →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x5c8#64)
        (ctx ∗ regsOwn rb5c8 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 64 ∗
          ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 devWord) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 inPtr) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1d0#64) 688 ∗
          VecHeapOwn m.Block nameCap namePtr peerName ∗ stdinBuf ∗
          openatCap ∗ fsEntries .full entries ∗ rest ∗
          CoinsSretPost m ((rb0.sp - 1248#64) + 0x1b8#64) rawCoins? pa1 sa1) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x568#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 64 ∗
        ptsToU64 ((rb0.sp - 1248#64) + 0x40#64) .full (BitVec.ofNat 64 peerName.length) ∗
        ptsToU64 ((rb0.sp - 1248#64) + 0x48#64) .full devWord ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
        ptsToU64 ((rb0.sp - 1248#64) + 0x58#64) .full (BitVec.ofNat 64 nameCap) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ VecHeapOwn m.Block nameCap namePtr peerName ∗
        stdinStream origStdin ∗ fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa0 sa0 ∗ rest) post := by
  have hrm := cliAllLoadedCtx_to_mainCore deps.loadedCtx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hio_ctx : ctx ⊢ IoLoadedCtx pl := Entails.trans hrm (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hmd2 : ctx ⊢ CliMainDataCtxPart2 pl := Entails.trans hrm (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)
  have hcoins := rodata_extract lanon_003f00a79e91920624d59726495b7b90_97Atom coinsPathBytes
    (Entails.trans hmd2 (by unfold CliMainDataCtxPart2; sep_cancel))
  have hcoins1 : ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64⌝ := hcoins.1
  have hcode_c : (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes) ⊢
      CodeAtomLoaded mainAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  have hctx_c : (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes) ⊢
      ctx := sepConj_elim_left _ _
  have hven_5a0 := deps.placement.hrm.no_veneers mainAtom.id 0x5a0
  have hven_5c4 := deps.placement.hrm.no_veneers mainAtom.id 0x5c4
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  set spF := rb0.sp - 1248#64
  obtain ⟨hs60_nz, hs60_al, hs60_bnd⟩ := spF_off_props 0x60 24 hspF_al hspF_ge hspF_bnd
  obtain ⟨hsb8_nz, hsb8_al, hsb8_bnd⟩ := spF_off_props 0x1b8 24 hspF_al hspF_ge hspF_bnd
  have hs_stdin_stk : 4320 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ mainStackRem m rstk := by
    dsimp [mainStackRem]; omega
  have hs_rf_stk : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ mainStackRem m rstk := by
    dsimp [mainStackRem]; omega
  have h59c : ∀ (rbS : MachineRegs),
      rbS.sp = spF → rbS.x19 = cstrBufPtr → rbS.x20 = tag → rbS.x22 = namePtr →
      rbS.x24 = BitVec.ofNat 64 pairsLen → rbS.x25 = x25Val → rbS.x28 = 0#64 →
      rbS.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rbS →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x59c#64)
        (ctx ∗ regsOwn rbS ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 64 ∗
          ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
          ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ ptsToUninit (spF + 0x50#64) 8 ∗
          ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
          ptsToUninit (spF + 0x60#64) 1056 ∗ VecHeapOwn m.Block nameCap namePtr peerName ∗
          stdinStream origStdin ∗ fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa0 sa0 ∗ rest) post := by
    intro rbS hsS h19S h20S h22S h24S h25S h28S h29S hsmS
    let rbS' : MachineRegs := { rbS with
      sp := spF, x19 := cstrBufPtr, x20 := tag, x22 := namePtr,
      x24 := BitVec.ofNat 64 pairsLen, x25 := x25Val, x28 := 0#64, x29 := rb0.sp - 96#64 }
    have heqS : rbS = rbS' := by
      cases rbS; dsimp only [rbS'] at hsS h19S h20S h22S h24S h25S h28S h29S ⊢
      rw [hsS, h19S, h20S, h22S, h24S, h25S, h28S, h29S]
    rw [show regsOwn rbS = regsOwn rbS' from congrArg regsOwn heqS, split_1056_stdin24 spF]; clear heqS
    sym_steps 1
    have hp_in : IO_CALL_PHYS ≤ pa0 := by omega
    have hs_in : IO_CALL_SLOTS ≤ sa0 := by omega
    sym_call (read_stdin_sym_ok m (spF + 0x60#64) origStdin pa0 sa0 deps.placement.io hio_ctx deps.mallocCtx)
    have hsm_rs := mainSimdPreserved_step hsmS hcs; clear hcs
    by_cases hcap_in : origStdin.length ≤ STDIN_CAP
    · simp only [hcap_in, ↓reduceIte]; sym_open_inv as ⟨inCap, inPtr, pa1, sa1, hinc_le, hpa1, hsa1⟩
      refine reaches_join_pair (spF + 0x60#64) (spF + 0x68#64) (BitVec.ofNat 64 inCap) inPtr
        (by rw [BitVec.add_assoc]; rfl) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      sym_steps 3
      refine reaches_forget_stdin24 spF (BitVec.ofNat 64 inCap) inPtr (BitVec.ofNat 64 origStdin.length)
        (by sep_frame; exact Entails.rfl) ?_
      rw [split_1056_coins spF]; sym_steps 5
      refine reaches_add_ro hcoins1 hcoins.2 fun hcp_bnd => ?_
      have hp1 : IO_CALL_PHYS ≤ pa1 := by omega
      have hs1 : IO_CALL_SLOTS ≤ sa1 := by omega
      refine Reaches.mono_pre (by sep_rw [openatCap_intro []]; sep_perm) ?_
      sym_call (AbiCallOk.mono_ctx hctx_c (read_file_coins_sym_ok m (spF + 0x1b8#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .full entries rawCoins? pa1 sa1 deps.placement.io hio_ctx deps.mallocCtx))
      have hsm_rf := mainSimdPreserved_step hsm_rs hcs; clear hcs
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb5c8 hrb5c8 => ?_
      exact reaches_perm (hk rb5c8 inPtr pa1 sa1 (RustVecU8Buf m.Block inCap inPtr origStdin)
        hpa1 hsa1 (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8])
        (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]; exact hsm_rf)
        (by simp only [decide_eq_true hcap_in, ↓reduceIte]; exact ⟨inCap, hinc_le, by rw [hrb5c8], by rw [hrb5c8], rfl⟩))
        (by dsimp only [CoinsSretPost, Option.getD]; simp only [BitVec.add_assoc]; sep_cancel)
    · simp only [hcap_in, ↓reduceIte]; sym_open_inv as ⟨remStdin, pa1, sa1, hpa1, hsa1⟩
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbR hrbR => ?_
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x68#64) (m := 8) (n := 8) (by decide),
          show (spF + 0x68#64) + 8#64 = spF + 0x70#64 by rw [BitVec.add_assoc]; rfl]
      refine reaches_materialize_u64 (spF + 0x68#64) (by sep_frame; exact Entails.rfl) fun w68 => ?_
      refine reaches_materialize_u64 (spF + 0x70#64) (by sep_frame; exact Entails.rfl) fun w70 => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbR ∗ (ptsTo (spF + 0x60#64) .full (leBytes64 (-1#64)) ∗
          ptsTo (spF + 0x68#64) .full (leBytes64 w68) ∗ ptsTo (spF + 0x70#64) .full (leBytes64 w70) ∗
          StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x78#64) 1032 ∗
          ptsToUninit spF 64 ∗ ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗
          ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
          VecHeapOwn m.Block nameCap namePtr peerName ∗ stdinStream remStdin ∗ fdCredit 1 ∗ fsEntries .full entries ∗
          m.Heap pa1 sa1 ∗ rest))
        (by dsimp only [ptsToU64]; sep_perm) ?_
      refine reaches_join_pair (spF + 0x60#64) (spF + 0x68#64) (-1#64) w68 (by rw [BitVec.add_assoc]; rfl)
        (by sep_frame; exact Entails.rfl) ?_
      rw [hrbR]; sym_steps 3
      refine reaches_forget_stdin24 spF (-1#64) w68 w70 (by sep_frame; exact Entails.rfl) ?_
      rw [split_1056_coins spF]; sym_steps 5
      refine reaches_add_ro hcoins1 hcoins.2 fun hcp_bnd => ?_
      have hp1 : IO_CALL_PHYS ≤ pa1 := by omega
      have hs1 : IO_CALL_SLOTS ≤ sa1 := by omega
      refine Reaches.mono_pre (by sep_rw [openatCap_intro remStdin]; sep_perm) ?_
      sym_call (AbiCallOk.mono_ctx hctx_c (read_file_coins_sym_ok m (spF + 0x1b8#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .full entries rawCoins? pa1 sa1 deps.placement.io hio_ctx deps.mallocCtx))
      have hsm_rf := mainSimdPreserved_step hsm_rs hcs; clear hcs
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb5c8 hrb5c8 => ?_
      exact reaches_perm (hk rb5c8 w68 pa1 sa1 emp
        hpa1 hsa1 (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8])
        (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]; exact hsm_rf)
        (by simp [decide_eq_false hcap_in, hrb5c8]))
        (by dsimp only [CoinsSretPost, Option.getD]; simp only [BitVec.add_assoc]; sep_cancel)
  rcases htag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rb_in : MachineRegs := { rb with sp := spF, x25 := 0x8000000000000002#64 }
    have heq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h25 ⊢; rw [hsp, h25]
    rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn heq]; clear heq; dsimp only [ptsToU64]; sym_steps 4; sym_branch hbr_hi
    exact reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbS hrbS => reaches_perm (h59c rbS (by rw [hrbS])
      (by rw [hrbS]; exact h19) (by rw [hrbS]; rfl) (by rw [hrbS]; exact h22) (by rw [hrbS]; exact h24) (by rw [hrbS])
      (by rw [hrbS]; exact h28) (by rw [hrbS]; exact h29) (by rw [hrbS]; exact hsimd)) (by sep_perm)
  · let rb_in : MachineRegs := { rb with sp := spF, x25 := 0x8000000000000003#64 }
    have heq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h25 ⊢; rw [hsp, h25]
    rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn heq]; clear heq; dsimp only [ptsToU64]; sym_steps 4; sym_branch hbr_hi
    exact reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbS hrbS => reaches_perm (h59c rbS (by rw [hrbS])
      (by rw [hrbS]; exact h19) (by rw [hrbS]; rfl) (by rw [hrbS]; exact h22) (by rw [hrbS]; exact h24) (by rw [hrbS])
      (by rw [hrbS]; exact h28) (by rw [hrbS]; exact h29) (by rw [hrbS]; exact hsimd)) (by sep_perm)

end LibsignalBinary.Proofs.Cli.MainExecMain2
