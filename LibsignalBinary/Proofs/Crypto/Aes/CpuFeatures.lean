/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import ProofLib.Process.ElfInit
import ProofLib.ABI.FrameAuto

/-!
# Verification of `cpufeatures::aarch64::getauxval_hwcap` & `features_aes::init_inner`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures

open Arm64 Arm64.Process
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  regsOwn StackBelow ptsTo ptsToU8 ptsToU64 emp Entails step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RWDataAtomInit rwDataAtomInit_realizes_bytes)
open AtomSep.Process (execveAuxvEntries)
open VerifiedLibraries.MuslRust (
  MuslRustLeavesPlacement MuslRustLeavesCtx muslRust_getauxval_ok
  getauxvalSpec encodeAuxvPairs lookupAuxvFirst ErrnoOwn
)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom
  rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (
  getauxvalHwcapSym AesPlacement AesLoadedCtx getauxvalHwcapSpec
)

private abbrev hwcapAtom := rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
private abbrev storageAtom := rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom

/-- Context-polymorphic `AbiCallOk` for `getauxval_hwcap` at its atom address. -/
theorem getauxval_hwcap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {libcAddr auxvPtr : BitVec 64} {dqLibc dqAuxv : Dfrac}
    {pairs : List (BitVec 64 × BitVec 64)}
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl)
    (hven :
      pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none)
    (hgetauxval :
      AbiCallOk onExit (pl.symAddr "getauxval") ctx
        (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id)
      ctx (getauxvalHwcapSpec libcAddr auxvPtr dqLibc dqAuxv pairs) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [getauxvalHwcapSpec]
  refine Reaches.mono_pre
    (P' := ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hnz, hbnd⟩ => ?_)
  sym_step
  have hok_target :
      AbiCallOk onExit (pl.callTarget hwcapAtom.id 0x04 (.sym "getauxval" false)) ctx
        (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs) := by
    simpa [LinkPlacement.callTarget, hven, LinkPlacement.targetBase] using hgetauxval
  refine Reaches.mono_pre ?_ (step_atom_tail_jump26_conseq
      (atom := hwcapAtom) (off := 0x04)
      (r := { offset := 0x04, kind := .jump26, target := .sym "getauxval" false, addend := 0 })
      (rb0 := rb0) (rb := { rb0 with x0 := 16#64 }) (cap := 32)
      (spec := getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs) (R := emp)
      hcode (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl
      {} hsp (Nat.le_refl 32) hok_target fun _ _ => by dsimp only [getauxvalSpec]; sep_perm)
  dsimp only [getauxvalSpec]
  have hp : 16#64 ≠ 23#64 ∧ 16#64 ≠ 0#64 ∧ (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 := ⟨by decide, by decide, hnz, hbnd⟩
  exact Entails.trans (AtomSep.pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)

/-- Symbol-addressed `AbiCallOk` for `getauxval_hwcap` against `VerifiedLibraries.MuslRust`. -/
theorem getauxval_hwcap_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (haes : ctx ⊢ AesLoadedCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  rw [hpl.sym_hwcap]
  exact getauxval_hwcap_atom_ok
    (Entails.trans haes (by unfold AesLoadedCtx; sep_perm))
    hpl.ven_hwcap_getauxval (muslRust_getauxval_ok hmusl hleaves auxvPtr dqLibc dqAuxv pairs)

/-! ## 2. `features_aes::STORAGE` Invariant & `features_aes::init_get::init_inner` -/

/-- Mangled symbol name for `aes::armv8::features::features_aes::STORAGE` (`1`-byte `.data` atom). -/
@[expose] def featuresAesStorageSym : String :=
  "_RNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGE"

/-- Mangled symbol name for `aes::armv8::features::features_aes::init_get::init_inner`. -/
@[expose] def featuresAesInitInnerSym : String :=
  "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner"

/-- Feature-detection byte cached in `features_aes::STORAGE`. -/
@[expose] def aesHwcapDetectByte (hwcap : BitVec 64) : BitVec 8 :=
  if (hwcap &&& 0x18#64) == 0#64 then 0#8 else 1#8

@[simp] theorem aesHwcapDetectByte_0x1b : aesHwcapDetectByte 0x2319fb#64 = 1#8 := rfl

/-- Reusable hardware-AES `features_aes::STORAGE` invariant (`0xff#8` or `1#8`). -/
@[expose] def AesHwStorageInv (pl : LinkPlacement) : SepProp :=
  ∃ₛ b : BitVec 8,
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗
    ⌜b = 0xff#8 ∨ b = 1#8⌝

private theorem AesHwStorageInv_of_val (pl : LinkPlacement) {b : BitVec 8}
    (hb : b = 0xff#8 ∨ b = 1#8) :
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ⊢ AesHwStorageInv pl :=
  Entails.trans (AtomSep.pure_sepConj_intro_right hb Entails.rfl)
    (AtomSep.sepExists_intro
      (fun b => ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) b)

theorem AesHwStorageInv_of_ff (pl : LinkPlacement) :
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 ⊢ AesHwStorageInv pl :=
  AesHwStorageInv_of_val pl (Or.inl rfl)

theorem AesHwStorageInv_of_one (pl : LinkPlacement) :
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ⊢ AesHwStorageInv pl :=
  AesHwStorageInv_of_val pl (Or.inr rfl)

/-- Initial `RWDataAtomInit` ownership of `features_aes::STORAGE` establishes `AesHwStorageInv pl`. -/
theorem AesHwStorageInv_init {pl : LinkPlacement}
    (hsym :
      pl.symAddr featuresAesStorageSym =
        pl.atomAddr rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom.id) :
    RWDataAtomInit rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom pl ⊢
      AesHwStorageInv pl := by
  refine Entails.trans (rwDataAtomInit_realizes_bytes storageAtom pl) ?_
  change ptsTo (pl.atomAddr storageAtom.id) .full [0xff#8] ⊢ _
  rw [← hsym]; exact AesHwStorageInv_of_ff pl

/-- `lookupAuxvFirst` on `execveAuxvEntries` resolves `AT_HWCAP` (`16#64`) to `inputs.init.auxv.hwcap`. -/
@[simp] theorem lookupAuxvFirst_execveAuxvEntries_hwcap (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    lookupAuxvFirst (execveAuxvEntries inputs phdrAddr phent phnum entryAddr) 16#64 =
      inputs.init.auxv.hwcap := rfl

/-- Persistent-context `AbiSpec` for `cpufeatures::aarch64::getauxval_hwcap()`. -/
@[expose] def getauxvalHwcapPersSpec (hwcapVal : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun _ => ErrnoOwn
  post := fun _ rb' => ⌜rb'.x0 = hwcapVal⌝ ∗ ErrnoOwn

/-- Persistent-auxv `AbiCallOk` for `getauxval_hwcap`. -/
theorem getauxval_hwcap_pers_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (haes : ctx ⊢ AesLoadedCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    {auxvPtr hwcapVal : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    (hauxv_ptr : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr)
    (hauxv_mem : ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs))
    (htags : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hbnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hval : lookupAuxvFirst pairs 16#64 = hwcapVal) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (getauxvalHwcapPersSpec hwcapVal) := by
  have hbase := getauxval_hwcap_ok (onExit := onExit) hpl hmusl haes hleaves
    auxvPtr .discarded .discarded pairs
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [getauxvalHwcapPersSpec]
  refine Reaches.conseq ?_ (fun _ => ?_) (hbase rb 32 hsp (Nat.le_refl 32))
  · dsimp only [getauxvalHwcapSpec]
    have hc1 : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr :=
      Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono_right ctx hauxv_ptr)
    have hc2 : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) :=
      Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (Entails.trans (AtomSep.sepConj_mono hc1 hauxv_mem) (by sep_perm))
    refine Entails.trans (AtomSep.sepConj_mono_left _ hc2) ?_
    have hp := AtomSep.pure_sepConj_intro_left (P := ErrnoOwn) (And.intro htags hbnd) Entails.rfl
    refine Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hp))) ?_
    sep_perm
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))
    dsimp only [getauxvalHwcapSpec]; rw [hval]; sep_cancel

/-- Generic AAPCS64 contract for `cpufeatures::aarch64::getauxval_hwcap` used by `init_inner`. -/
@[expose] def hwcapCalleeSpec (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := hwcapStackNeed
  pre := fun _ => hwcapPre
  post := fun _ rb' => ⌜rb'.x0 = hwcapVal⌝ ∗ hwcapPost

/-- AAPCS64 contract for `features_aes::init_get::init_inner`. -/
@[expose] def featuresAesInitInnerSpec (pl : LinkPlacement) (oldVal : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := 16 + hwcapStackNeed
  pre := fun _ =>
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full oldVal ∗ hwcapPre
  post := fun _ rb' =>
    ⌜rb'.x0 = (aesHwcapDetectByte hwcapVal).zeroExtend 64⌝ ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full (aesHwcapDetectByte hwcapVal) ∗
    hwcapPost

/-- Atom-addressed `AbiCallOk` for `features_aes::init_get::init_inner` (`0-sorry`). -/
theorem features_aes_init_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldVal : BitVec 8) (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl)
    (hven :
      pl.veneerAt
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id 0x08 = none)
    (hhwcap :
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id)
      ctx (featuresAesInitInnerSpec pl oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [featuresAesInitInnerSpec]
  sym_stack_alloc 16; sym_steps; sym_call hhwcap
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = hwcapVal⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  rw [hx0]; sym_steps; sym_stack_free; sym_ret
  · by_cases hz : (hwcapVal &&& 0x18#64) = 0#64 <;> simp [aesHwcapDetectByte, hz]
  · by_cases hz : (hwcapVal &&& 0x18#64) = 0#64 <;>
      · simp [aesHwcapDetectByte, hz]
        exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.bupd_intro _)

/-- Symbol-addressed `AbiCallOk` for `features_aes::init_get::init_inner` (`0-sorry`). -/
theorem features_aes_init_inner_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldVal : BitVec 8) (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp)
    (hsym :
      pl.symAddr featuresAesInitInnerSym =
        pl.atomAddr
          rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl)
    (hven :
      pl.veneerAt
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id 0x08 = none)
    (hhwcap :
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost)) :
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerSpec pl oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  rw [hsym]
  exact features_aes_init_inner_atom_ok oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost
    hcode hven hhwcap

/-- Hardware-enabled (`AT_HWCAP = 0x2319fb#64`) contract for `features_aes::init_get::init_inner`. -/
@[expose] def featuresAesInitInnerHwSpec (pl : LinkPlacement) (oldVal : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full oldVal ∗ ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = 1#64⌝ ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
    ErrnoOwn

#derive_abi_frames featuresAesInitInnerHwSpec

/-- Concrete `AT_HWCAP = 0x2319fb#64` `AbiCallOk` for `features_aes::init_get::init_inner`. -/
theorem features_aes_init_inner_hw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (oldVal : BitVec 8)
    (hpl : AesPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (haes : ctx ⊢ AesLoadedCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (hsym_init :
      pl.symAddr featuresAesInitInnerSym =
        pl.atomAddr
          rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id)
    (hcode_init :
      ctx ⊢ CodeAtomLoaded
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl)
    (hven_init :
      pl.veneerAt
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id 0x08 = none)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    (hauxv_ptr : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr)
    (hauxv_mem : ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs))
    (htags : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hbnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hhw : lookupAuxvFirst pairs 16#64 = 0x2319fb#64) :
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl oldVal) :=
  features_aes_init_inner_sym_ok oldVal 0x2319fb#64 32 ErrnoOwn ErrnoOwn
    hsym_init hcode_init hven_init
    (getauxval_hwcap_pers_ok hpl hmusl haes hleaves hauxv_ptr hauxv_mem htags hbnd hhw)

end LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
