/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom
import LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
import LibsignalBinary.Proofs.Runtime.StartupCli.InitLibcTid

/-!
# Zero-Engine-Bump Transparent `execve` Stack & `td->tid` Startup Facade (`StartupCli.Top`)

Public entry point for [LibsignalBinary](../../../../README.md):
1. **Gap A (`TransparentExecveStackLayout` without `ExecveInfoUnfold`)**:
   loader carving (`loadState_transparent_sp`, `loadState_transparent_stack_extract`),
   `argv` (`cstrPaddedPtsTo` / `ArgvCstrsOwn`), and `auxv` extraction.
2. **Gap B (`ptsToU32 (tp - 0xa8#64) .discarded 1#32` `td->tid` persistence across CRT startup)**:
   `init_libc_with_tid_sym_ok` and `muslRust_start_tid_reaches`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.Top

open Arm64 ProofLib
open Arm64.Process (ElfImage ProcessInputs AuxvValid ProcessOutcome
  argBytes argLimit ARG_MAX STK_LIM STACK_BASE_MIN TASK_SIZE)
open AtomSep (SepProp SepPersistent Entails AbiSpec AbiCallOk Reaches
  MachineRegs CalleeSavedPreserved memPool StackBelow ptsTo ptsToU64
  ptsTo_append regsOwn pers_dup affine_elim sepConj_mono
  sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen)
open AtomSep.Process (platformCStringBytes execveStackBaseNat execveStackBase
  execveArgvPtr execveEnvpPtr execveAuxvPtr argv_envp_count_bounds sp_and_neg16_eq_self
  packCStringList_eq cstrFlatBytes_split_getElem
  rlimits_eq_default_of_valid buildInitialStack_eq_ok loadState_stack_extract)
open VerifiedLibraries.MuslRust (startAtom start_cAtom libc_start_mainAtom encodeAuxvPairs
  lookupAuxvFirst memsetUninitSpec memcpySpec MuslRustInitLibcPlacement MuslRustStartPlacement
  startCRustCtx muslRustStartCtx libcStartMainRustCtx initLibcRustCtx
  libcStartEnvpPtr_eq_execveEnvpPtr stage2StackNeed MuslRustStage2Hooks libc_start_main_reaches)
open LibsignalBinary.Proofs.Runtime.Defs (cstrPaddedPtsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  cstrFlatBytes cstrAddrsFrom transparentInfoLen transparentInfoBaseNat
  transparentRandomAddr transparentArgvStrBase transparentArgvAddrs transparentAuxvEntries
  transparentFixedAuxvEntries transparentInitialSpNat
  transparentInitialSp transparentInfoBytes transparentFrameBytes
  transparentArgvPairs ArgvCstrsOwn TransparentExecveStackLayout initLibcTidSpec)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom (
  length_transparentArgvAddrs length_transparentAuxvEntries
  length_transparentInfoBytes transparent_nat_bounds transparentAuxvEntries_tag_ne_zero)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackProj (
  ptsTo_mid valid_and_sp argc_ptsTo argv0_ptr_ptsTo info_ptsTo argv_ptr_ptsTo
  auxv_entry_ptsTo auxv_null_ptsTo transparentInfoBytes_eq)

/-! ## 1. Process Initial World & Transparent Stack Carving -/

private theorem except_ite_err_ok {ε α : Type} {P : Prop} [Decidable P]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if P then Except.error msg else k) = Except.ok v) : ¬ P ∧ k = Except.ok v := by
  split at h
  · cases h
  · rename_i hnp; exact ⟨hnp, h⟩

private theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = Except.ok v) : ∃ x, m = Except.ok x ∧ f x = Except.ok v := by
  cases hm : m with
  | error e => simp [hm, bind, Except.bind] at h
  | ok x => simp [hm, bind, Except.bind] at h; exact ⟨x, rfl, h⟩

theorem loadState_transparent_sp {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    let stackRegion : Snapshot.Region :=
      { start := transparentInitialSp inputs
        perm  := Perm.rw
        bytes := transparentFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }
    img.WellFormed = true ∧ s0.sp = transparentInitialSp inputs ∧
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize := by
  have hb := transparent_nat_bounds hvalid
  have hbld_ok := buildInitialStack_eq_ok (img := img) hvalid (by omega)
  have hrlim := rlimits_eq_default_of_valid hvalid
  unfold ElfImage.loadState at hload; dsimp only at hload
  obtain ⟨hnwf, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok hload
  rw [hbld_ok] at hbld; injection hbld with hpair; injection hpair with hsp hreg
  subst hsp hreg
  simp only [hrlim, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hok
  injection hok with hs0; subst hs0
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hnwf
  exact ⟨hnwf, rfl, rfl⟩

theorem loadState_transparent_stack_extract {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      |==> (StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            TransparentExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) :=
  loadState_stack_extract hvalid hbrk hload

/-! ## 2. Transparent `argv` (`cstrPaddedPtsTo`) & `auxv` Extraction (`0` `ExecveInfoUnfold`) -/

theorem transparent_random_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (transparentRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
  StackProj.random_ptsTo

theorem transparent_argvAddrs_eq (inputs : ProcessInputs) :
    transparentArgvAddrs inputs = cstrAddrsFrom (transparentArgvStrBase inputs) 0 inputs.argv := by
  dsimp only [transparentArgvAddrs, AtomSep.Process.execveArgvAddrs, ElfInitCore.execveArgvAddrsFor]
  rw [packCStringList_eq]

theorem transparent_argvPairs_length (inputs : ProcessInputs) :
    (transparentArgvPairs inputs).length = inputs.argv.length - 1 := by
  unfold transparentArgvPairs; simp

private theorem arg_env_len_le {inputs : ProcessInputs} (hv : inputs.Valid) :
    8 * (inputs.argv.length + inputs.envp.length) ≤ 6291456 := by
  have htot := hv.1.total
  unfold argBytes argLimit ARG_MAX STK_LIM at htot
  simp only [Nat.max_def, Nat.min_def] at htot; repeat (split at htot <;> try omega)

theorem transparent_argvPtr_tail_bound {inputs : ProcessInputs} (hv : inputs.Valid) :
    (execveArgvPtr (transparentInitialSp inputs) + 8#64).toNat +
      8 * (transparentArgvPairs inputs).length ≤ 2 ^ 64 := by
  have hb := transparent_nat_bounds hv; have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hsp_le : transparentInitialSpNat inputs ≤ inputs.init.stackTop.toNat := by
    have := hb.2.2.2.2.1; have := hb.2.2.2.2.2.1; omega
  have htop_le : inputs.init.stackTop.toNat ≤ 2 ^ 48 := htask ▸ hb.2.2.1
  have harg_le := arg_env_len_le hv
  unfold execveArgvPtr
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl, BitVec.toNat_add,
    hb.2.2.2.2.2.2.1, show (16#64 : BitVec 64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (by omega), transparent_argvPairs_length]
  omega

theorem transparent_cstrPadded_at {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.argv.length) :
    let argPtr := (transparentArgvAddrs inputs)[j]'(by rw [StackGeom.length_transparentArgvAddrs]; exact hj)
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ pad : List (BitVec 8),
        ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * j)) .discarded argPtr ∗
        cstrPaddedPtsTo argPtr .discarded inputs.argv[j] pad := by
  intro argPtr
  let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
  have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
  refine Entails.trans (Entails.trans hdup (sepConj_mono_left E valid_and_sp)) ?_
  refine pure_sepConj_elim_left fun ⟨hv, _, _⟩ => ?_
  have hb := transparent_nat_bounds hv; have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hinfo_eq_top := hb.2.2.2.2.2.1
  have htop_le : inputs.init.stackTop.toNat ≤ 2 ^ 48 := htask ▸ hb.2.2.1
  have hrand_nat : (transparentRandomAddr inputs).toNat = transparentInfoBaseNat inputs := hb.2.2.2.2.2.2.2.2
  have hbase_pos : 0 < transparentInfoBaseNat inputs := by
    have : STACK_BASE_MIN = 2 ^ 38 := rfl
    have := hb.1; have := hb.2.2.2.1; have := hb.2.2.2.2.1; omega
  let padBelow := ElfInitCore.execveInfoPadBelowFor Arm64.Process.arm64ElfCfg inputs
  let padAbove := ElfInitCore.execveInfoPadAboveFor Arm64.Process.arm64ElfCfg inputs
  obtain ⟨pre, post, hflat, haddr_rel, _⟩ := cstrFlatBytes_split_getElem (transparentArgvStrBase inputs) 0 inputs.argv hj
  let tailAll := post ++ cstrFlatBytes inputs.envp ++ (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8
  let pad7 := tailAll.take 7
  have hpad7_len : pad7.length = 7 := List.length_take_of_le (by dsimp only [tailAll]; simp; omega)
  have hinfo_eq : transparentInfoBytes inputs =
      (inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
        platformCStringBytes ++ List.replicate padAbove 0#8 ++ pre) ++
        (inputs.argv[j] ++ [0#8] ++ pad7) ++ (tailAll.drop 7) := by
    have h0 := transparentInfoBytes_eq inputs; dsimp only [padBelow, padAbove] at h0 ⊢
    have htd : tailAll = pad7 ++ tailAll.drop 7 := (List.take_append_drop 7 tailAll).symm
    have hflat' : cstrFlatBytes inputs.argv = pre ++ (inputs.argv[j] ++ [0#8]) ++ post := hflat
    rw [h0, hflat']; dsimp only [tailAll, pad7] at htd ⊢
    simp only [List.append_assoc] at htd ⊢; conv => lhs; rw [htd]
  let preAll := inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
    platformCStringBytes ++ List.replicate padAbove 0#8 ++ pre
  have hpre_len : preAll.length = ((16 + padBelow) + (platformCStringBytes.length + padAbove)) + pre.length := by
    dsimp only [preAll]; simp [hv.2.1.1.random16]; omega
  have hargPtr_eq : argPtr = transparentRandomAddr inputs + BitVec.ofNat 64 preAll.length := by
    have hget : argPtr = transparentArgvStrBase inputs + BitVec.ofNat 64 pre.length := by
      dsimp only [argPtr]; simp only [transparent_argvAddrs_eq, Nat.zero_add] at haddr_rel ⊢; exact haddr_rel
    rw [hget, show transparentArgvStrBase inputs =
        transparentRandomAddr inputs + BitVec.ofNat 64 ((16 + padBelow) + (platformCStringBytes.length + padAbove)) by
      dsimp only [transparentArgvStrBase, transparentRandomAddr, AtomSep.Process.execveArgvStrBase,
        AtomSep.Process.execveRandomAddr, ElfInitCore.execveArgvStrBaseFor,
        ElfInitCore.execvePlatformAddrFor, platformCStringBytes, padBelow, padAbove]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hpre_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  have htot_le : preAll.length + (inputs.argv[j].length + 1 + pad7.length) ≤ transparentInfoLen inputs := by
    have h1 := length_transparentInfoBytes hv.2.1.1.random16; rw [hinfo_eq] at h1
    dsimp only [preAll] at h1 ⊢; simp only [List.length_append, List.length_singleton] at h1 ⊢; omega
  have harg_nat : argPtr.toNat = transparentInfoBaseNat inputs + preAll.length := by
    rw [hargPtr_eq, BitVec.toNat_add, hrand_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcstr : E ⊢ cstrPaddedPtsTo argPtr .discarded inputs.argv[j] pad7 := by
    unfold cstrPaddedPtsTo
    refine pure_sepConj_intro_left ⟨fun hz => by have := congrArg BitVec.toNat hz; simp at this; omega,
      hv.1.no_nul.1 _ (List.getElem_mem hj), by omega, by omega⟩ ?_
    rw [hargPtr_eq]
    exact Entails.trans (info_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr))
      (ptsTo_mid (transparentRandomAddr inputs) .discarded hinfo_eq
        (by rw [length_transparentInfoBytes hv.2.1.1.random16]; omega))
  exact Entails.trans (Entails.trans hdup (sepConj_mono
    (argv_ptr_ptsTo (sp := sp) (inputs := inputs) (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum)
      (entryAddr := entryAddr) hj) hcstr))
    (sepExists_intro (fun pad => ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * j)) .discarded argPtr ∗
      cstrPaddedPtsTo argPtr .discarded inputs.argv[j] pad) pad7)

private theorem transparent_argvCstrsOwn_drop {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ∀ rem ≤ inputs.argv.length,
      let fullPairs := (transparentArgvAddrs inputs).zip inputs.argv
      let k := inputs.argv.length - rem
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        ArgvCstrsOwn (execveArgvPtr sp + BitVec.ofNat 64 (8 * k)) (fullPairs.drop k) := by
  intro rem; induction rem with
  | zero =>
    intro _ fullPairs k
    rw [show k = fullPairs.length by dsimp only [k, fullPairs]; simp,
      List.drop_length]; unfold ArgvCstrsOwn; exact affine_elim _
  | succ rem ih =>
    intro hle fullPairs k
    have hlen_z : fullPairs.length = inputs.argv.length := by
      dsimp only [fullPairs]; simp
    have hk_lt : k < fullPairs.length := by dsimp only [k]; omega
    rw [List.drop_eq_getElem_cons hk_lt]
    have hget_z : fullPairs[k]'hk_lt =
        ((transparentArgvAddrs inputs)[k]'(by rw [length_transparentArgvAddrs]; omega), inputs.argv[k]'(by omega)) := by
      dsimp only [fullPairs]; exact List.getElem_zip
    rw [hget_z]; unfold ArgvCstrsOwn
    let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
    have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
    have htail := ih (by omega); dsimp only at htail
    rw [show inputs.argv.length - rem = k + 1 by dsimp only [k]; omega] at htail
    rw [show (execveArgvPtr sp + BitVec.ofNat 64 (8 * k)) + 8#64 =
        execveArgvPtr sp + BitVec.ofNat 64 (8 * (k + 1)) by
      rw [BitVec.add_assoc]; congr 1
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)]
    exact Entails.trans hdup (sepConj_mono (transparent_cstrPadded_at (sp := sp) (phdrAddr := phdrAddr)
      (phent := phent) (phnum := phnum) (entryAddr := entryAddr) (by omega)) htail)

theorem transparent_argvCstrsOwn {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ArgvCstrsOwn (execveArgvPtr sp + 8#64) (transparentArgvPairs inputs) := by
  have hpos : 1 ≤ inputs.argv.length := List.length_pos_iff.mpr hv.1.argc_pos
  have h := transparent_argvCstrsOwn_drop (sp := sp) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    (inputs.argv.length - 1) (by omega)
  dsimp only at h
  rw [show inputs.argv.length - (inputs.argv.length - 1) = 1 by omega,
    show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at h; exact h

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; simp only [encodeAuxvPairs, List.length_append, List.length_cons]
    have hk : (leBytes64 k).length = 8 := rfl; have hv : (leBytes64 v).length = 8 := rfl
    rw [hk, hv, ih]; omega

private theorem transparent_auxv_encode_drop {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    (hmax : (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length ≤ 24) :
    ∀ rem ≤ (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length,
      let pairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
      let k := pairs.length - rem
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        ptsTo (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (encodeAuxvPairs (pairs.drop k)) := by
  have hadd8 : ∀ n, (execveAuxvPtr sp inputs + BitVec.ofNat 64 n) + 8#64 =
      execveAuxvPtr sp inputs + BitVec.ofNat 64 (n + 8) := fun n => by
    rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add n 8).symm
  intro rem; induction rem with
  | zero =>
    intro _ pairs k
    rw [show k = pairs.length from Nat.sub_zero _, List.drop_length]
    refine Entails.trans (auxv_null_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)) ?_
    unfold encodeAuxvPairs ptsToU64; rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
    change _ ⊢ ptsTo _ .discarded _ ∗ ptsTo ((_ + _) + 8#64) .discarded _
    rw [hadd8]; exact Entails.rfl
  | succ rem ih =>
    intro hle pairs k
    have hk_lt : k < pairs.length := by dsimp only [k, pairs] at hle ⊢; omega
    rw [List.drop_eq_getElem_cons hk_lt]; rcases hp : pairs[k] with ⟨t, v⟩
    have hentry := auxv_entry_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hk_lt
    dsimp only at hentry; rw [hp] at hentry
    have hpair :
        (ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded t ∗
          ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded v) ⊢
        ptsTo (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (leBytes64 t ++ leBytes64 v) := by
      unfold ptsToU64; rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
      change _ ⊢ ptsTo _ .discarded _ ∗ ptsTo ((_ + _) + 8#64) .discarded _
      rw [hadd8]; exact Entails.rfl
    have hih := ih (by omega); dsimp only at hih
    rw [show pairs.length - rem = k + 1 by dsimp only [k, pairs] at hle ⊢; omega] at hih
    let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
    have hdup : E ⊢ E ∗ E := by rw [← pers_dup E]; exact Entails.rfl
    refine Entails.trans hdup (Entails.trans (sepConj_mono (Entails.trans hentry hpair) hih) ?_)
    change _ ⊢ ptsTo _ .discarded ((leBytes64 t ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (k + 1)))
    conv => rhs; rw [ptsTo_append (by rw [encodeAuxvPairs_length, List.length_drop, show (leBytes64 t ++ leBytes64 v).length = 16 from rfl]; dsimp only [pairs]; omega)]
    rw [show BitVec.ofNat 64 (leBytes64 t ++ leBytes64 v).length = 16#64 from rfl,
      show (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) + 16#64 =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (k + 1)) by
        rw [BitVec.add_assoc]; congr 1
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)]
    dsimp only [pairs]; exact Entails.rfl

theorem transparent_auxv_encode {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveAuxvPtr sp inputs) .discarded
        (encodeAuxvPairs (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr)) := by
  have hlen : (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length ≤ 24 := by
    rw [length_transparentAuxvEntries]; have := hv.2.1.1.extra_le; omega
  have h := transparent_auxv_encode_drop (sp := sp) (phdrAddr := phdrAddr)
    (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hlen
    (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length (Nat.le_refl _)
  dsimp only at h; simpa [Nat.sub_self] using h

theorem transparent_auxv_props {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} (hv : inputs.Valid) :
    let sp := transparentInitialSp inputs
    let auxvPtr := execveAuxvPtr sp inputs
    let pairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
    (∀ p ∈ pairs, p.1 ≠ 0#64) ∧ (∀ p ∈ pairs, p.1 = 25#64 → p.2 = transparentRandomAddr inputs) ∧
    lookupAuxvFirst pairs 16#64 = inputs.init.auxv.hwcap ∧
    lookupAuxvFirst pairs 25#64 = transparentRandomAddr inputs ∧
    lookupAuxvFirst pairs 23#64 = 0#64 ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    inputs.init.auxv.randomBytes.length = 16 ∧ (transparentRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 := by
  intro sp auxvPtr pairs
  have hauxv : AuxvValid inputs.init.auxv := hv.2.1.1
  have hrand : ∀ p ∈ pairs, p.1 = 25#64 → p.2 = transparentRandomAddr inputs := by
    intro p hp ht; rcases List.mem_append.mp hp with hfix | hext
    · unfold AtomSep.Process.execveFixedAuxvEntries Arm64.Process.AuxvTag.phdr Arm64.Process.AuxvTag.phent
        Arm64.Process.AuxvTag.phnum Arm64.Process.AuxvTag.pagesz Arm64.Process.AuxvTag.base
        Arm64.Process.AuxvTag.flags Arm64.Process.AuxvTag.entry Arm64.Process.AuxvTag.uid
        Arm64.Process.AuxvTag.euid Arm64.Process.AuxvTag.gid Arm64.Process.AuxvTag.egid
        Arm64.Process.AuxvTag.platform Arm64.Process.AuxvTag.hwcap Arm64.Process.AuxvTag.clktck
        Arm64.Process.AuxvTag.secure Arm64.Process.AuxvTag.random Arm64.Process.AuxvTag.hwcap2
        Arm64.Process.AuxvTag.execfn at hfix
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfix
      rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | cases ht
    · exact False.elim ((hauxv.extra_fresh.2 p hext).1
        (ht ▸ (by decide : (25#64 : BitVec 64) ∈ Arm64.Process.AuxvTag.fixedTags)))
  have hb := transparent_nat_bounds hv; have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hsp_le : transparentInitialSpNat inputs ≤ inputs.init.stackTop.toNat := by
    have := hb.2.2.2.2.1; have := hb.2.2.2.2.2.1; omega
  have hinfo_le : transparentInfoBaseNat inputs ≤ inputs.init.stackTop.toNat := by
    have := hb.2.2.2.2.2.1; omega
  have htop_le : inputs.init.stackTop.toNat ≤ 2 ^ 48 := htask ▸ hb.2.2.1
  have harg_le := arg_env_len_le hv
  have hp_len := length_transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
  have hextra_le := hauxv.extra_le
  have hauxv_nat : auxvPtr.toNat =
      transparentInitialSpNat inputs + 8 * (inputs.argv.length + inputs.envp.length + 3) := by
    dsimp only [auxvPtr, sp, execveAuxvPtr]
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (inputs.argv.length + inputs.envp.length + 3) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hrand_nat : (transparentRandomAddr inputs).toNat = transparentInfoBaseNat inputs := hb.2.2.2.2.2.2.2.2
  have hp_len' : pairs.length = 18 + inputs.init.auxv.extra.length := hp_len
  exact ⟨transparentAuxvEntries_tag_ne_zero phdrAddr phent phnum entryAddr hauxv,
    hrand, rfl, rfl, hauxv.nonsecure, by omega, hauxv.random16, by omega⟩

/-! ## 3. `td->tid` Startup Chain & CRT Entry `_start` over `TransparentExecveStackLayout` -/

theorem init_libc_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat) (phdrBytes tdataBytes : List (BitVec 8))
    (oldTp : BitVec 64) (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes oldTp) :=
  InitLibcTid.init_libc_with_tid_sym_ok sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
    phdrBytes tdataBytes oldTp hpl hmemset hmemcpy

private theorem zeroExtend64_truncate32_argc {inputs : ProcessInputs} (hv : inputs.Valid) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 64 inputs.argv.length).truncate 32) =
      BitVec.ofNat 64 inputs.argv.length := by
  have hlt : inputs.argv.length < 2 ^ 31 := (argv_envp_count_bounds hv).2.2.1
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem transparentExecveStackLayout_startup_dup64 {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = transparentInitialSp inputs ∧ sp.toNat % 16 = 0⌝ ∗
      ptsToU64 sp .discarded (BitVec.ofNat 64 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr sp) .discarded (transparentArgvStrBase inputs) ∗
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ∗
      TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr := by
  let E := TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr
  change E ⊢ _
  rw [pers_dup E]; refine sepConj_mono valid_and_sp ?_
  rw [pers_dup E]; refine sepConj_mono argc_ptsTo ?_
  rw [pers_dup E]; refine sepConj_mono argv0_ptr_ptsTo ?_
  rw [← pers_dup E]; exact Entails.refl E

theorem muslRust_start_tid_reaches {onExit : ProcessOutcome → Prop}
    {ctx postCtx preInit R R_main R_exit : SepProp} [SepPersistent ctx] [SepPersistent postCtx]
    {pl : LinkPlacement} {rb : MachineRegs} {cap : Nat}
    {inputs : ProcessInputs} {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {initLibcSpec mainSpec : AbiSpec} {post : BitVec 64 → SepProp}
    (hpl : MuslRustStartPlacement pl) (hk : MuslRustStage2Hooks onExit pl (ctx ∗ postCtx))
    (hctx : ctx ⊢ muslRustStartCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0)
    (hcap : max (48 + initLibcSpec.stackNeed) (stage2StackNeed hk.sInit mainSpec.stackNeed hk.sFini) ≤ cap)
    (hinit_libc : AbiCallOk onExit (pl.symAddr "__init_libc") ctx initLibcSpec)
    (hinit_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = transparentArgvStrBase inputs →
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ⊢ initLibcSpec.pre rb_in)
    (hinit_post : ∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
      inputs.Valid → rb_in.x0 = execveEnvpPtr rb.sp inputs → rb_in.x1 = transparentArgvStrBase inputs →
      initLibcSpec.post rb_in rb_out ⊢ postCtx ∗ hk.P0)
    (hpost_locks : postCtx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hmain : AbiCallOk onExit (pl.symAddr "main") (ctx ∗ postCtx) mainSpec)
    (hmain_x30 : mainSpec.FrameX30)
    (hmain_pre : ∀ rb_in : MachineRegs, inputs.Valid →
      rb_in.x0 = BitVec.ofNat 64 inputs.argv.length → rb_in.x1 = execveArgvPtr rb.sp →
      rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ hk.P3 ∗ R) ⊢
        mainSpec.pre rb_in ∗ R_main)
    (hmain_post : ∀ rb_in rb_main : MachineRegs, CalleeSavedPreserved rb_in rb_main →
      inputs.Valid → rb_in.x0 = BitVec.ofNat 64 inputs.argv.length →
      rb_in.x1 = execveArgvPtr rb.sp → rb_in.x2 = execveEnvpPtr rb.sp inputs →
      (mainSpec.post rb_in rb_main ∗ R_main) ⊢ hk.exitSpec.pre rb_main ∗ R_exit) :
    Reaches onExit (pl.atomAddr startAtom.id)
      (ctx ∗ regsOwn rb ∗ TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗
        StackBelow rb.sp cap ∗ preInit ∗ R) post := by
  have hcode_start : ctx ⊢ CodeAtomLoaded startAtom pl := Entails.trans hctx (sepConj_elim_left _ _)
  have hctx_sc : ctx ⊢ startCRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 := Entails.trans hctx (sepConj_elim_right _ _)
  have hcode_sc : ctx ⊢ CodeAtomLoaded start_cAtom pl := Entails.trans hctx_sc (sepConj_elim_left _ _)
  have hr1 := Entails.trans hctx_sc (sepConj_elim_right _ _)
  have hgot_init : ctx ⊢ GotSlotFrozen pl (.sym "_init" true) := Entails.trans hr1 (sepConj_elim_left _ _)
  have hr2 := Entails.trans hr1 (sepConj_elim_right _ _)
  have hgot_fini : ctx ⊢ GotSlotFrozen pl (.sym "_fini" true) := Entails.trans hr2 (sepConj_elim_left _ _)
  have hr3 := Entails.trans hr2 (sepConj_elim_right _ _)
  have hgot_main : ctx ⊢ GotSlotFrozen pl (.sym "main" false) := Entails.trans hr3 (sepConj_elim_left _ _)
  have hctx_lsm : ctx ⊢ libcStartMainRustCtx pl hk.fn0 hk.fn1 hk.fn2 hk.fnFini0 :=
    Entails.trans hr3 (sepConj_elim_right _ _)
  refine Reaches.mono_pre
    (P' := ⌜inputs.Valid ∧ rb.sp = transparentInitialSp inputs ∧ rb.sp.toNat % 16 = 0⌝ ∗
      ctx ∗ regsOwn rb ∗ ptsToU64 rb.sp .discarded (BitVec.ofNat 64 inputs.argv.length) ∗
      ptsToU64 (execveArgvPtr rb.sp) .discarded (transparentArgvStrBase inputs) ∗ StackBelow rb.sp cap ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ transparentExecveStackLayout_startup_dup64))) (by sep_cancel)) ?_
  refine Reaches.pure_left fun ⟨hv, _, hsp_al⟩ => ?_
  sym_steps 5; rw [sp_and_neg16_eq_self hsp_al]
  have hcall_sc : pl.callTarget startAtom.id 0x18 (.sym "_start_c" false) = pl.atomAddr start_cAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_start_c, LinkPlacement.targetBase, hpl.start_c_sym]
  sym_jump; rw [hcall_sc]; sym_steps 9
  have hcall_lsm : pl.callTarget start_cAtom.id 0x24 (.sym "__libc_start_main" false) =
      pl.atomAddr libc_start_mainAtom.id := by
    simp [LinkPlacement.callTarget, hpl.ven_lsm, LinkPlacement.targetBase, hpl.start_main_sym]
  sym_jump; rw [hcall_lsm]
  have hmain_addr : pl.targetBase (.sym "main" false) = pl.symAddr "main" := rfl
  have henvp_val := libcStartEnvpPtr_eq_execveEnvpPtr (sp := rb.sp) hv
  have hargc_trunc := zeroExtend64_truncate32_argc hv
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ StackBelow rb.sp cap ∗
      ptsToU64 (rb.sp + 8#64) .discarded (transparentArgvStrBase inputs) ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit) ∗
      (TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R))
    (by change _ ⊢ _; rw [show execveArgvPtr rb.sp = rb.sp + 8#64 from rfl]; sep_cancel) ?_
  refine libc_start_main_reaches
    (preInit := TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ preInit)
    (R := TransparentExecveStackLayout rb.sp inputs phdrAddr phent phnum entryAddr ∗ R)
    (R_main := R_main) (R_exit := R_exit)
    hpl.toMuslRustLibcStartMainPlacement hk hctx_lsm hsp_al hcap hinit_libc
    (fun rb_in hx0_in hx1_in => hinit_pre rb_in hv
      (by rw [show rb.sp + 8#64 = execveArgvPtr rb.sp from rfl, henvp_val] at hx0_in; exact hx0_in) hx1_in)
    (fun rb_in rb_out hcs_i hx0_in hx1_in => hinit_post rb_in rb_out hcs_i hv
      (by rw [show rb.sp + 8#64 = execveArgvPtr rb.sp from rfl, henvp_val] at hx0_in; exact hx0_in) hx1_in)
    hpost_locks (by simpa [hmain_addr] using hmain) hmain_x30
    (fun rb_in hx0_m hx1_m hx2_m => by
      have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
      simp only [hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
      exact Entails.trans (sepConj_mono_right _ (sepConj_elim_right _ _))
        (Entails.trans (by sep_perm) (hmain_pre rb_in hv hx0_m hx1_m hx2_m)))
    (fun rb_in rb_main hcs_m hx0_m hx1_m hx2_m => by
      have hargv_eq : rb.sp + 8#64 = execveArgvPtr rb.sp := rfl
      simp only [hargc_trunc, hargv_eq, henvp_val] at hx0_m hx1_m hx2_m
      exact hmain_post rb_in rb_main hcs_m hv hx0_m hx1_m hx2_m)

end LibsignalBinary.Proofs.Runtime.StartupCli.Top
