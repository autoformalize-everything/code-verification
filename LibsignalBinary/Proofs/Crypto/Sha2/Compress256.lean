/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.Compress256Decomp

/-!
# `AbiCallOk` Verification of `sha2::sha256::compress256` (`Compress256`)

Proves layout-independent hardware `AbiCallOk` contracts (`compress256_hw_atom_ok` and
`compress256_sym_ok`) for `_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256` in
`GeneratedLean.CryptoAtoms`, dispatching through `cpufeatures` `sha2_hwcap::STORAGE` (`HWCAP_SHA2`)
and tail-jumping to `sha2::sha256::aarch64_sha2::compress`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress256

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  ptsTo ptsToU8 emp Entails sepExists_intro pure_sepConj_intro_right
  rwDataAtomInit_realizes_bytes realizeRODataBytes
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded RWDataAtomInit)
open CryptoGames.HMAC (ShaState chunks64)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom
  rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom
  rNvNtCsdxtPBhYKizk_4sha26consts3K32Atom
  rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom
  sha2_cst16_off0Atom sha2_cst16_off10Atom sha2_cst16_off20Atom sha2_cst16_off30Atom
  sha2_cst16_off40Atom sha2_cst16_off50Atom sha2_cst16_off60Atom sha2_cst16_off70Atom
  sha2_cst16_off80Atom sha2_cst16_off90Atom sha2_cst16_offa0Atom sha2_cst16_offb0Atom
  sha2_cst16_offc0Atom sha2_cst16_offd0Atom sha2_cst16_offe0Atom sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256Hw (
  Sha2Cst16Loaded aarch64Sha2CompressSpec aarch64_sha2_compress_atom_ok
)

/-! ## 1. Exported Symbol, `sha2_hwcap::STORAGE` Invariant, Placement, & Context -/

/-- Mangled Rust symbol name for `sha2::sha256::compress256`. -/
@[expose] def compress256Sym : String :=
  "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256"

/-- Reusable hardware-SHA256 `sha2_hwcap::STORAGE` invariant (`0xff#8` uninitialized or `1#8` enabled). -/
@[expose] def Sha256HwStorageInv (pl : LinkPlacement) : SepProp :=
  ∃ₛ b : BitVec 8,
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full b ∗
    ⌜b = 0xff#8 ∨ b = 1#8⌝

theorem Sha256HwStorageInv_of_ff (pl : LinkPlacement) :
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full 0xff#8 ⊢
      Sha256HwStorageInv pl := by
  unfold Sha256HwStorageInv
  apply Entails.trans _ (sepExists_intro _ 0xff#8)
  exact pure_sepConj_intro_right (Or.inl rfl) Entails.rfl

theorem Sha256HwStorageInv_of_one (pl : LinkPlacement) :
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full 1#8 ⊢
      Sha256HwStorageInv pl := by
  unfold Sha256HwStorageInv
  apply Entails.trans _ (sepExists_intro _ 1#8)
  exact pure_sepConj_intro_right (Or.inr rfl) Entails.rfl

/-- Initial `RWDataAtomInit` ownership of `sha2_hwcap::STORAGE` (`[0xff#8]`) establishes `Sha256HwStorageInv pl`. -/
theorem Sha256HwStorageInv_init (pl : LinkPlacement) :
    RWDataAtomInit rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom pl ⊢
      Sha256HwStorageInv pl :=
  Entails.trans (rwDataAtomInit_realizes_bytes _ pl) (Sha256HwStorageInv_of_ff pl)

/-- Static symbol-to-atom and veneer-absence placement conditions for `sha2::sha256::compress256`. -/
structure Compress256Placement (pl : LinkPlacement) : Prop where
  sym_compress256 :
    pl.symAddr compress256Sym =
      pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id := by decide
  ven_hwcap :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id 0x1df8 = none := by decide
  ven_tail :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id 0x1e34 = none := by decide

@[expose] def Compress256Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom pl ∗
  CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom pl ∗
  RODataAtomLoaded rNvNtCsdxtPBhYKizk_4sha26consts3K32Atom pl ∗
  RODataAtomLoaded sha2_cst16_off0Atom pl ∗ RODataAtomLoaded sha2_cst16_off10Atom pl ∗
  RODataAtomLoaded sha2_cst16_off20Atom pl ∗ RODataAtomLoaded sha2_cst16_off30Atom pl ∗
  RODataAtomLoaded sha2_cst16_off40Atom pl ∗ RODataAtomLoaded sha2_cst16_off50Atom pl ∗
  RODataAtomLoaded sha2_cst16_off60Atom pl ∗ RODataAtomLoaded sha2_cst16_off70Atom pl ∗
  RODataAtomLoaded sha2_cst16_off80Atom pl ∗ RODataAtomLoaded sha2_cst16_off90Atom pl ∗
  RODataAtomLoaded sha2_cst16_offa0Atom pl ∗ RODataAtomLoaded sha2_cst16_offb0Atom pl ∗
  RODataAtomLoaded sha2_cst16_offc0Atom pl ∗ RODataAtomLoaded sha2_cst16_offd0Atom pl ∗
  RODataAtomLoaded sha2_cst16_offe0Atom pl ∗ RODataAtomLoaded sha2_cst16_offf0Atom pl

instance instSepPersistentCompress256Ctx (pl : LinkPlacement) :
    SepPersistent (Compress256Ctx pl) := by
  unfold Compress256Ctx; infer_instance

/-! ## 2. State Layout & `AbiSpec` Contracts (`compress256HwSpec`, `compress256Spec`) -/

/-- 32-byte little-endian byte encoding of the 8 `u32` chaining words in `ShaState`. -/
@[expose] def sha256StateBytes (st : ShaState) : List (BitVec 8) :=
  st.toList.flatMap Arm64.leBytes32

/-- Spatial ownership of a 32-byte SHA-256 chaining state at `ptr`. -/
@[expose] def sha256StateAt (ptr : BitVec 64) (dq : Dfrac) (st : ShaState) : SepProp :=
  ptsTo ptr dq (sha256StateBytes st)

/-- Parameterized hardware `AbiSpec` for `sha2::sha256::compress256` threading `hwcapInv`. -/
@[expose] def compress256HwSpec (pl : LinkPlacement) (hwcapSN : Nat) (hwcapInv : SepProp)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max 32 hwcapSN
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 64 * nBlocks⌝ ∗
    (Sha256HwStorageInv pl ∗ hwcapInv ∗
      sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha256HwStorageInv pl ∗ hwcapInv ∗
    sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-- Standard hardware `AbiSpec` for `sha2::sha256::compress256` (`208` B stack, `emp` `hwcap` invariant). -/
@[expose] def compress256Spec (pl : LinkPlacement)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 64 * nBlocks⌝ ∗
    (Sha256HwStorageInv pl ∗
      sha256StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha256HwStorageInv pl ∗
    sha256StateAt statePtr .full ((chunks64 blocksBytes).foldl sha256CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-! ## 3. VDec `LowIR` Proof & Top-Level `AbiCallOk` Contracts -/

open VDec.IR (CalleeEnv IRReaches wpOps_call1)
open VDec.Lift (
  calleeEnvOfList abiCallSpec CalleeAbiEnv calleeAbiEnv_4 calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEntryOk_data liftFnAtom_abi_sound_withMaxCalleeStack
  irFnOk_abi3 abiCallPost symAddrOfSigs
)
open GeneratedLean.VDec.Compress256Decomp (
  compress256MachCFG compress256Hints compress256IR compress256_decompiled compress256_all64)

private def compress256Callees (pl : LinkPlacement) (hwcapVal : BitVec 64) (hwcapSN : Nat)
    (hwcapInv : SepProp) (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : CalleeEnv :=
  calleeEnvOfList pl compress256MachCFG.symSigs
    [fun s => s = abiCallSpec 0 1 (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv),
     fun s => s = abiCallSpec 3 0 (aarch64Sha2CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks),
     fun _ => False, fun _ => False]

/-- Atom-addressed hardware `AbiCallOk` contract for `sha2::sha256::compress256` (`0-sorry`). -/
theorem compress256_hw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {hwcapVal : BitVec 64} {hwcapSN : Nat} {hwcapInv : SepProp}
    (hpl : Compress256Placement pl) (hctx : ctx ⊢ Compress256Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x40#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.id) ctx
      (compress256HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  let callees := compress256Callees pl hwcapVal hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks
  have hcallees : CalleeAbiEnv onExit rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom pl ctx
      (Nat.max 32 hwcapSN) compress256MachCFG.symSigs callees compress256MachCFG.sretSyms :=
    calleeAbiEnv_4
      (calleeEntryOk_abi rfl
        (fun r hr hk ht => by
          rw [(by decide : ∀ r ∈ rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym getauxvalHwcapSym false → r.offset = 0x1df8)
            r hr hk ht]; exact hpl.ven_hwcap)
        (fun _ hs => ⟨_, hs, {}, Nat.le_max_right _ _, hhwcap⟩))
      (calleeEntryOk_abi_atom rfl
        (fun r hr hk ht => by
          rw [(by decide : ∀ r ∈ rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            r.target = .atom rNvNtNtCsdxtPBhYKizk_4sha26sha25612aarch64_sha28compressAtom.id 0 → r.offset = 0x1e34)
            r hr hk ht]; exact hpl.ven_tail)
        (fun _ hs => ⟨_, hs, {}, Nat.le_max_left _ _, aarch64_sha2_compress_atom_ok
          (Entails.trans hctx (by dsimp only [Compress256Ctx]; sep_perm))
          (Entails.trans hctx (by dsimp only [Compress256Ctx, Sha2Cst16Loaded]; sep_perm))
          statePtr blocksPtr dqBlk initState blocksBytes nBlocks⟩))
      calleeEntryOk_data calleeEntryOk_data
  refine liftFnAtom_abi_sound_withMaxCalleeStack rNvNtCsdxtPBhYKizk_4sha26sha25611compress256Atom
    compress256MachCFG compress256Hints compress256IR callees _ 3 0 (Nat.max 32 hwcapSN)
    (Entails.trans hctx (by dsimp only [Compress256Ctx]; sep_perm))
    compress256_decompiled compress256_all64 rfl rfl rfl rfl {} hcallees ?_
  apply irFnOk_abi3; intro ab a0 a1 a2
  rw [show compress256IR.allocas = [60] from rfl]
  dsimp only [compress256HwSpec, Sha256HwStorageInv]
  conv => arg 7; rw [AtomSep.sepConj_assoc]
  apply IRReaches.pure_left; rintro ⟨rfl, rfl, rfl, hblk_len⟩
  conv => arg 7; rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine IRReaches.exists_left fun b => ?_
  refine IRReaches.conseq (by sep_perm) (IRReaches.pure_left fun hb : b = 0xff#8 ∨ b = 1#8 => ?_)
  have htail {P}
      (hP : P ⊢ ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full 1#8 ∗
        hwcapInv ∗ sha256StateAt a0 .full initState ∗ ptsTo a1 dqBlk blocksBytes ∗
        VDec.IR.allocasUninit ab [60] 0) :
      IRReaches compress256IR callees ab
        (fun rv => abiCallPost (compress256HwSpec pl hwcapSN hwcapInv a0 a1 dqBlk initState blocksBytes nBlocks)
          [.i64 a0, .i64 a1, .i64 (BitVec.ofNat 64 nBlocks)] 0 rv ∗ VDec.IR.allocasUninit ab [60] 0)
        22 [.i64 a0, .i64 a1, .i64 (BitVec.ofNat 64 nBlocks)] P
        (abiCallPost (compress256HwSpec pl hwcapSN hwcapInv a0 a1 dqBlk initState blocksBytes nBlocks)
          [.i64 a0, .i64 a1, .i64 (BitVec.ofNat 64 nBlocks)] 0) := by
    ir_enter
    refine ⟨abiCallSpec 3 0 (aarch64Sha2CompressSpec a0 a1 dqBlk initState blocksBytes nBlocks),
      Sha256HwStorageInv pl ∗ hwcapInv, rfl, ?_, fun rv => ?_⟩
    · ir_abi_simp; refine Entails.trans (Entails.trans hP (AtomSep.sepConj_mono_left _ (Sha256HwStorageInv_of_one pl))) ?_
      dsimp only [aarch64Sha2CompressSpec, sha256StateAt, sha256StateBytes,
        LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs.shaStateBytes]
      have hp : a0 = a0 ∧ a1 = a1 ∧ BitVec.ofNat 64 nBlocks = BitVec.ofNat 64 nBlocks ∧
          blocksBytes.length = 64 * nBlocks := ⟨rfl, rfl, rfl, hblk_len⟩
      exact Entails.trans (AtomSep.pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
    · cases rv with
      | nil =>
        ir_abi_simp; dsimp only [compress256HwSpec, aarch64Sha2CompressSpec, sha256StateAt, sha256StateBytes,
          LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs.shaStateBytes]
        sep_frame
      | cons _ _ => dsimp only [abiCallSpec, abiCallPost]; exact AtomSep.pure_sepConj_elim_left False.elim
  have hsym2 : callees.symAddr 2 = pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id := by
    simp [callees, compress256Callees, calleeEnvOfList, symAddrOfSigs, compress256MachCFG]; rfl
  ir_enter; rw [hsym2]; ir_steps
  rcases hb with rfl | rfl
  · ir_branch_bv h1; · simp at h1
    ir_enter; ir_branch_bv h2; ·
      ir_enter
      apply wpOps_call1 (spec := abiCallSpec 0 1 (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv))
        (R := ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha25610sha2_hwcap7STORAGE_0Atom.id) .full 0xff#8 ∗
          sha256StateAt a0 .full initState ∗ ptsTo a1 dqBlk blocksBytes ∗
          VDec.IR.allocasUninit ab [60] 0) rfl
      · ir_abi_simp; dsimp only [hwcapCalleeSpec]; sep_perm
      · intro v0; ir_abi_simp; dsimp only [hwcapCalleeSpec]
        ir_pure_left hv0; subst hv0; ir_pure; rw [hsym2]
        have hbit6 : v0.getLsbD 6 = true := by
          cases hb6 : v0.getLsbD 6
          · exfalso; apply hhw_bit; apply BitVec.eq_of_getLsbD_eq; intro i hi
            rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
            by_cases h6 : i = 6
            · subst h6; rw [hb6, Bool.false_and]
            · rw [show (0x40#64).getLsbD i = false by revert i hi h6; decide, Bool.and_false]
          · rfl
        have hbyte : ((v0.truncate 32 >>> 6) &&& 1#32).truncate 8 = 1#8 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
            BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
          interval_cases i <;> simp [hbit6]
        ir_store8_at 0xff#8, rfl
        rw [hbyte]
        ir_branch_bv h3
        · rw [hbit6] at h3; exact Bool.noConfusion h3
        · exact htail (by sep_frame)
    · simp at h2
  · ir_branch_bv h1; · exact htail (by sep_frame)
    · simp at h1

/-- Symbol-addressed hardware `AbiCallOk` contract for `_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256` (`0-sorry`). -/
theorem compress256_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : Compress256Placement pl) (hctx : ctx ⊢ Compress256Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x40#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : ShaState) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr compress256Sym) ctx
      (compress256Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  rw [hpl.sym_compress256,
    (by unfold compress256Spec compress256HwSpec; congr 1
        · funext rb; sep_perm
        · funext rb rb'; sep_perm :
      compress256Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks =
        compress256HwSpec pl 32 emp statePtr blocksPtr dqBlk initState blocksBytes nBlocks)]
  exact compress256_hw_atom_ok hpl hctx hhw_bit hhwcap statePtr blocksPtr dqBlk
    initState blocksBytes nBlocks

end LibsignalBinary.Proofs.Crypto.Sha2.Compress256
