/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.Compress512Decomp

/-!
# `AbiCallOk` Hardware SHA-512 Contracts (`Crypto.Sha2.Compress512`)

Proves layout-independent `AbiCallOk` contracts (`compress512_hw_atom_ok` and `compress512_sym_ok`)
for `_RNvNtCsdxtPBhYKizk_4sha26sha51211compress512` dispatching via `sha3_hwcap` (`cpufeatures`)
to `_RNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compress` in `GeneratedLean.CryptoAtoms`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress512

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  ptsTo ptsToU8 emp Entails sepExists_intro pure_sepConj_intro_right
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded RWDataAtomInit
  rwDataAtomInit_realizes_bytes
)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoVerification.E2E (Sha512State chunks128 sha512StateBytesLE)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom
  rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom
  rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom
  lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
  sha2_cst16_off100Atom sha2_cst16_off110Atom sha2_cst16_off120Atom sha2_cst16_off130Atom
  sha2_cst16_off140Atom sha2_cst16_off150Atom sha2_cst16_off160Atom sha2_cst16_off170Atom
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase (Sha512Cst16Ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512Hw (
  Aarch64Sha3Ctx aarch64Sha3CompressSpec aarch64_sha3_compress_atom_ok
)

/-! ## 1. Exported Symbol, `sha3_hwcap::STORAGE` Invariant, Placement, & Persistent Context -/

/-- Mangled Rust symbol name for `sha2::sha512::compress512`. -/
@[expose] def compress512Sym : String :=
  "_RNvNtCsdxtPBhYKizk_4sha26sha51211compress512"

/-- Writable `sha2::sha512::sha3_hwcap::STORAGE` byte invariant (`0xff#8` uninitialized or `1#8` HW-enabled). -/
@[expose] def Sha512HwStorageInv (pl : LinkPlacement) : SepProp :=
  ∃ₛ b : BitVec 8,
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full b ∗
    ⌜b = 0xff#8 ∨ b = 1#8⌝

theorem Sha512HwStorageInv_of_ff (pl : LinkPlacement) :
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full 0xff#8 ⊢
      Sha512HwStorageInv pl := by
  unfold Sha512HwStorageInv
  apply Entails.trans _ (sepExists_intro _ 0xff#8)
  exact pure_sepConj_intro_right (Or.inl rfl) Entails.rfl

theorem Sha512HwStorageInv_of_one (pl : LinkPlacement) :
    ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full 1#8 ⊢
      Sha512HwStorageInv pl := by
  unfold Sha512HwStorageInv
  apply Entails.trans _ (sepExists_intro _ 1#8)
  exact pure_sepConj_intro_right (Or.inr rfl) Entails.rfl

theorem Sha512HwStorageInv_init (pl : LinkPlacement) :
    RWDataAtomInit rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom pl ⊢
      Sha512HwStorageInv pl :=
  Entails.trans (rwDataAtomInit_realizes_bytes _ pl) (Sha512HwStorageInv_of_ff pl)

/-- Link-placement hypotheses required by `sha2::sha512::compress512`. -/
structure Compress512Placement (pl : LinkPlacement) : Prop where
  sym_compress512 :
    pl.symAddr compress512Sym =
      pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id := by decide
  ven_hwcap :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id 0x25e4 = none := by decide
  ven_tail :
    pl.veneerAt rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id 0x2624 = none := by decide

@[expose] def Compress512Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom pl ∗
  CodeAtomLoaded rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom pl ∗
  RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ∗
  RODataAtomLoaded sha2_cst16_off100Atom pl ∗ RODataAtomLoaded sha2_cst16_off110Atom pl ∗
  RODataAtomLoaded sha2_cst16_off120Atom pl ∗ RODataAtomLoaded sha2_cst16_off130Atom pl ∗
  RODataAtomLoaded sha2_cst16_off140Atom pl ∗ RODataAtomLoaded sha2_cst16_off150Atom pl ∗
  RODataAtomLoaded sha2_cst16_off160Atom pl ∗ RODataAtomLoaded sha2_cst16_off170Atom pl

instance instSepPersistentCompress512Ctx (pl : LinkPlacement) :
    SepPersistent (Compress512Ctx pl) := by
  unfold Compress512Ctx; infer_instance

/-! ## 2. State Layout & `AbiSpec` Definitions (`compress512HwSpec`, `compress512Spec`) -/

/-- 64-byte little-endian byte encoding of the 8 `u64` chaining words in `Sha512State`. -/
@[expose] def sha512StateBytes (st : Sha512State) : List (BitVec 8) :=
  st.toList.flatMap Arm64.leBytes64

/-- Bridge showing `sha512StateBytes` is definitionally identical to `E2E.sha512StateBytesLE`. -/
theorem sha512StateBytes_eq_sha512StateBytesLE (st : Sha512State) :
    sha512StateBytes st = sha512StateBytesLE st := rfl

/-- Spatial ownership of a 64-byte SHA-512 chaining state at `ptr`. -/
@[expose] def sha512StateAt (ptr : BitVec 64) (dq : Dfrac) (st : Sha512State) : SepProp :=
  ptsTo ptr dq (sha512StateBytes st)

/-- Parameterized hardware `AbiSpec` for `sha2::sha512::compress512` threading `hwcapInv`. -/
@[expose] def compress512HwSpec (pl : LinkPlacement) (hwcapSN : Nat) (hwcapInv : SepProp)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 256 + Nat.max 48 hwcapSN
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 128 * nBlocks⌝ ∗
    (Sha512HwStorageInv pl ∗ hwcapInv ∗
      sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha512HwStorageInv pl ∗ hwcapInv ∗
    sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

/-- `emp`-instantiated (`304` B stack) `AbiSpec` for `sha2::sha512::compress512`. -/
@[expose] def compress512Spec (pl : LinkPlacement)
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : AbiSpec where
  stackNeed := 304
  pre := fun rb =>
    ⌜rb.x0 = statePtr ∧ rb.x1 = blocksPtr ∧ rb.x2 = BitVec.ofNat 64 nBlocks ∧
      blocksBytes.length = 128 * nBlocks⌝ ∗
    (Sha512HwStorageInv pl ∗
      sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)
  post := fun _ _ =>
    Sha512HwStorageInv pl ∗
    sha512StateAt statePtr .full ((chunks128 blocksBytes).foldl sha512CompressState initState) ∗
    ptsTo blocksPtr dqBlk blocksBytes

#derive_abi_frames compress512Spec

/-! ## 3. VDec `LowIR` Proof & Top-Level `AbiCallOk` Contracts -/

open VDec.IR (CalleeEnv IRReaches wpOps_call1)
open VDec.Lift (
  calleeEnvOfList abiCallSpec CalleeAbiEnv calleeAbiEnv_4 calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEntryOk_data liftFnAtom_abi_sound_withMaxCalleeStack
  irFnOk_abi3 irReaches_noAllocas abiCallPost symAddrOfSigs
)
open GeneratedLean.VDec.Compress512Decomp (
  compress512MachCFG compress512Hints compress512IR compress512_decompiled compress512_all64)

private def compress512Callees (pl : LinkPlacement) (hwcapVal : BitVec 64) (hwcapSN : Nat)
    (hwcapInv : SepProp) (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) : CalleeEnv :=
  calleeEnvOfList pl compress512MachCFG.symSigs
    [fun s => s = abiCallSpec 0 1 (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv),
     fun s => s = abiCallSpec 3 0 (aarch64Sha3CompressSpec statePtr blocksPtr dqBlk initState blocksBytes nBlocks),
     fun _ => False, fun _ => False]

/-- Hardware-dispatched `AbiCallOk` for `rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom`. -/
theorem compress512_hw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {hwcapVal : BitVec 64} {hwcapSN : Nat} {hwcapInv : SepProp}
    (hpl : Compress512Placement pl) (hctx : ctx ⊢ Compress512Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.id) ctx
      (compress512HwSpec pl hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  let callees := compress512Callees pl hwcapVal hwcapSN hwcapInv statePtr blocksPtr dqBlk initState blocksBytes nBlocks
  have hcallees : CalleeAbiEnv onExit rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom pl ctx
      (Nat.max 48 hwcapSN) compress512MachCFG.symSigs callees compress512MachCFG.sretSyms :=
    calleeAbiEnv_4
      (calleeEntryOk_abi rfl
        (fun r hr hk ht => by
          rw [(by decide : ∀ r ∈ rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym getauxvalHwcapSym false → r.offset = 0x25e4)
            r hr hk ht]; exact hpl.ven_hwcap)
        (fun _ hs => ⟨_, hs, {}, Nat.le_max_right _ _, hhwcap⟩))
      (calleeEntryOk_abi_atom rfl
        (fun r hr hk ht => by
          rw [(by decide : ∀ r ∈ rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            r.target = .atom rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom.id 0 → r.offset = 0x2624)
            r hr hk ht]; exact hpl.ven_tail)
        (fun _ hs => ⟨_, hs, {}, Nat.le_max_left _ _, aarch64_sha3_compress_atom_ok
          (Entails.trans hctx (by dsimp only [Compress512Ctx, Aarch64Sha3Ctx, Sha512Cst16Ctx]; sep_perm))
          statePtr blocksPtr dqBlk initState blocksBytes nBlocks⟩))
      calleeEntryOk_data calleeEntryOk_data
  refine liftFnAtom_abi_sound_withMaxCalleeStack rNvNtCsdxtPBhYKizk_4sha26sha51211compress512Atom
    compress512MachCFG compress512Hints compress512IR callees _ 3 0 (Nat.max 48 hwcapSN)
    (Entails.trans hctx (by dsimp only [Compress512Ctx]; sep_perm))
    compress512_decompiled compress512_all64 rfl rfl rfl rfl {} hcallees ?_
  apply irFnOk_abi3; intro ab a0 a1 a2; apply irReaches_noAllocas rfl
  dsimp only [compress512HwSpec, Sha512HwStorageInv]
  apply IRReaches.pure_left; rintro ⟨rfl, rfl, rfl, hblk_len⟩
  rw [AtomSep.sepExists_sepConj_left]; refine IRReaches.exists_left fun b => ?_
  refine IRReaches.conseq (by sep_perm) (IRReaches.pure_left fun hb : b = 0xff#8 ∨ b = 1#8 => ?_)
  have htail {P}
      (hP : P ⊢ ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full 1#8 ∗
        hwcapInv ∗ sha512StateAt a0 .full initState ∗ ptsTo a1 dqBlk blocksBytes) :
      IRReaches compress512IR callees ab
        (abiCallPost (compress512HwSpec pl hwcapSN hwcapInv a0 a1 dqBlk initState blocksBytes nBlocks)
          [.i64 a0, .i64 a1, .i64 (BitVec.ofNat 64 nBlocks)] 0)
        26 [.i64 a0, .i64 a1, .i64 (BitVec.ofNat 64 nBlocks)] P := by
    ir_enter
    refine ⟨abiCallSpec 3 0 (aarch64Sha3CompressSpec a0 a1 dqBlk initState blocksBytes nBlocks),
      Sha512HwStorageInv pl ∗ hwcapInv, rfl, ?_, fun rv => ?_⟩
    · ir_abi_simp; refine Entails.trans (Entails.trans hP (AtomSep.sepConj_mono_left _ (Sha512HwStorageInv_of_one pl))) ?_
      dsimp only [aarch64Sha3CompressSpec, sha512StateAt]; rw [sha512StateBytes_eq_sha512StateBytesLE]
      have hp : a0 = a0 ∧ a1 = a1 ∧ BitVec.ofNat 64 nBlocks = BitVec.ofNat 64 nBlocks ∧
          blocksBytes.length = 128 * nBlocks := ⟨rfl, rfl, rfl, hblk_len⟩
      exact Entails.trans (AtomSep.pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
    · cases rv with
      | nil =>
        ir_abi_simp; dsimp only [compress512HwSpec, aarch64Sha3CompressSpec, sha512StateAt]
        rw [sha512StateBytes_eq_sha512StateBytesLE]; sep_frame
      | cons _ _ => dsimp only [abiCallSpec, abiCallPost]; exact AtomSep.pure_sepConj_elim_left False.elim
  have hsym2 : callees.symAddr 2 = pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id := by
    simp [callees, compress512Callees, calleeEnvOfList, symAddrOfSigs, compress512MachCFG]; rfl
  ir_enter; rw [hsym2]; ir_steps
  rcases hb with rfl | rfl
  · ir_branch_bv h1; · simp at h1
    ir_enter; ir_branch_bv h2; ·
      ir_enter
      apply wpOps_call1 (spec := abiCallSpec 0 1 (hwcapCalleeSpec hwcapVal hwcapSN hwcapInv hwcapInv))
        (R := ptsToU8 (pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id) .full 0xff#8 ∗
          sha512StateAt a0 .full initState ∗ ptsTo a1 dqBlk blocksBytes) rfl
      · ir_abi_simp; dsimp only [hwcapCalleeSpec]; sep_perm
      · intro v0; ir_abi_simp; dsimp only [hwcapCalleeSpec]
        ir_pure_left hv0; subst hv0; ir_pure; rw [hsym2]
        have hcond : ConditionHolds .EQ (AtomSep.logicalPState (v0 &&& BitVec.zeroExtend 64 2228224#32)) = false := by
          ir_bv; exact beq_eq_false_iff_ne.mpr hhw_bit
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]; ir_store8_at 0xff#8, rfl
        ir_branch_bv h3; · exfalso; exact hhw_bit (beq_iff_eq.mp h3)
        exact htail (by sep_frame)
    · simp at h2
  · ir_branch_bv h1; · exact htail (by sep_frame)
    · simp at h1

/-- Symbol-addressed `AbiCallOk` contract (`304` B stack, `emp` hwcap invariant) for `compress512`. -/
theorem compress512_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : Compress512Placement pl) (hctx : ctx ⊢ Compress512Ctx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    (statePtr blocksPtr : BitVec 64) (dqBlk : Dfrac)
    (initState : Sha512State) (blocksBytes : List (BitVec 8)) (nBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr compress512Sym) ctx
      (compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks) := by
  rw [hpl.sym_compress512,
    (by unfold compress512Spec compress512HwSpec; congr 1
        · funext rb; sep_perm
        · funext rb rb'; sep_perm :
      compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks =
        compress512HwSpec pl 32 emp statePtr blocksPtr dqBlk initState blocksBytes nBlocks)]
  exact compress512_hw_atom_ok hpl hctx hhw_bit hhwcap
    statePtr blocksPtr dqBlk initState blocksBytes nBlocks

end LibsignalBinary.Proofs.Crypto.Sha2.Compress512
