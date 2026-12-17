/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.GroundDefs
public import ProofLib.Logic.Core
public import ProofLib.Logic.ABI
public import ProofLib.Object.StaticTypes
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.StageHookBase
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Protocol.CoreVerify2
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math

/-!
# Stage-1 Crypto & Protocol `StepReaches` Hook Transition Rules (`Stage1HookRules`)

Concrete `Arm64.State`-level `StepReaches Program.pureMem` hook transition rules for the three
Stage-1 verified cryptographic/protocol functions in `libsignal-cli`:

1. `hook_x25519_dh_stepReaches` (`StaticSecret::diffie_hellman`, `stackNeed = 1808`),
2. `hook_derive_pk_stepReaches` (`PrivateKey::derive_public_key_bytes`, `stackNeed = 1920`),
3. `hook_verify_sig_stepReaches` (`PublicKey::verify_signature`, `stackNeed = 9472`, zero
   `mallocng` heap dependency).
-/

public section

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules

open Arm64
open AtomSep (
  AbiCallOk AbiSpec Entails GroundHoldsAt MachineRegs Reaches SepNoStop SepPersistent SepProp
  SigStateInvState StackBelow UserVaMappedMem bupd_frame_r bupd_mono memPool ptsTo ptsToU8
  ptsToU32 ptsToU64 pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right
  regsOwn sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono
  sepConj_mono_left sepConj_mono_right sepExists_intro tpidrOwn
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.Arm64.FastExec (
  NoSvcInMem groundHoldsAt_ptsTo_full_readBytes maskMem stepReaches_mono
)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.MuslRust (
  ErrnoOwn MuslAllocDepsCtx MuslRustLeavesCtx MuslRustLeavesPlacement encodeAuxvPairs
  errno_locationAtom getauxvalAtom getauxvalSpec getauxval_sym_ok lookupAuxvFirst memcpyAtom
  memcpyUninitSpec memcpy_uninit_sym_ok memsetAtom memsetUninitSpec memset_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  x25519DiffieHellmanSym x25519PublicKeyFromSecretSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx Curve25519Placement Ed51Rep curve25519_holds x25519Rfc7748DhCallSpec
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (
  AesPlacement getauxvalHwcapSpec getauxvalHwcapSym
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  getauxval_hwcap_atom_ok hwcapCalleeSpec
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Compress512Ctx Compress512Placement Sha512HwStorageInv compress512HwSpec compress512Sym
  compress512_hw_atom_ok sha512StateAt
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCoreCtx ProtocolPlacementCore
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx ProtocolPlacementExtra derivePublicKeyBytesSym derive_public_key_bytes_sym_ok
  x25519PublicFromStaticSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  sha512CompressBlocksCallSpec
  x25519PublicFromStaticCallSpec x25519PublicFromStaticCallSpec_frameX16
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigPure publicKeyVerifySigSpec publicKeyVerifySigSym
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2 (
  public_key_verify_sig_sym_ok
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (
  chunks128_eq_map_range
)
open Symbolic.BugInjection.Proofs.CliExec.StageHookBase (
  StageHookPost abiCallOk_slices_stepReaches abiCallOk_sret_stepReaches
  leBytes32_read32_eq_readBytes4 ptsTo_stack_bupd_stackBelow readBytes_length roListSep
  rwListDom rwListSep
)

/-! ## 1. Shared Predicates & `Stage1HookPost` Re-exports -/

export Symbolic.BugInjection.Proofs.CliExec.StageHookBase (
  inRange stackRange WritableRange ReadableBytes
  inRange_eq_true_iff inRange_eq_false_iff inRange_one_iff inRange_iff_noWrap stackRange_iff
)

/-- Common `Arm64.State`-level post-state invariants guaranteed by all Stage-1 verified
    crypto/protocol hook transitions returning to `x30`. -/
abbrev Stage1HookPost (writableDom : BitVec 64 → Bool) (s0 sf : State) : Prop :=
  StageHookPost writableDom (s0.readReg64 Reg.x30) s0 sf

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs, Arm64.leBytes64]
  | cons _ rest ih =>
    simp only [encodeAuxvPairs, List.length_append, List.length_cons, ih]
    have h8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by simp [Arm64.leBytes64]
    rw [h8, h8]; omega

/-! ## 2. Hook 1: `StaticSecret::diffie_hellman` (`stackNeed = 1808`) -/

/-- Writable address footprint of `StaticSecret::diffie_hellman`:
    `stack [sp - 1808, sp) ∪ [sretPtr, sretPtr + 32)`. -/
@[expose] def x25519DhWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Bool :=
  stackRange sp 1808 a || inRange sretPtr 32 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `x25519_dalek::x25519::StaticSecret::diffie_hellman` (`stackNeed = 1808`). -/
theorem hook_x25519_dh_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {skPtr pkPtr sretPtr : BitVec 64} {skBs pkBs : List (BitVec 8)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr x25519DiffieHellmanSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 1808 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = skPtr)
    (hx1 : s0.readReg64 Reg.x1 = pkPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hsk_len : skBs.length = 32)
    (hpk_len : pkBs.length = 32)
    (hsk_bnd : skPtr.toNat + 32 ≤ 2 ^ 64)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1808#64) 1808)
    (hsret_rw : WritableRange s0.mem sretPtr 32)
    (hsk_rd : ReadableBytes s0.mem frozenDom skPtr skBs)
    (hpk_rd : ReadableBytes s0.mem frozenDom pkPtr pkBs)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 1808 a = true → inRange sretPtr 32 a = false)
    (hdisj_w_sk : ∀ a, x25519DhWritableDom s0.sp sretPtr a = true → inRange skPtr 32 a = false)
    (hdisj_w_pk : ∀ a, x25519DhWritableDom s0.sp sretPtr a = true → inRange pkPtr 32 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : Curve25519Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> Curve25519LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage1HookPost (x25519DhWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 32 = CryptoGames.RFC7748.x25519 skBs pkBs) s0 := by
  let spec : AbiSpec := x25519Rfc7748DhCallSpec 1808 skPtr pkPtr sretPtr .discarded .discarded skBs pkBs
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, x25519Rfc7748DhCallSpec]; infer_instance
  refine abiCallOk_sret_stepReaches (cap := 1808) (outLen := 32)
    (wDom := x25519DhWritableDom s0.sp sretPtr)
    (roSlices := [(skPtr, skBs), (pkPtr, pkBs)]) (spec := spec)
    (fun _ => rfl) hrun hpc hsp16 hsp_ge (Nat.le_refl 1808) (by omega) (by omega)
    (by simp [CryptoGames.RFC7748.x25519, VerifiedLibraries.Common.natToLeBytes])
    hstack_rw hsret_rw hdisj_stack_sret
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hsk_rd, by dsimp only; omega⟩
        · exact ⟨hpk_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hsk_len.symm ▸ hdisj_w_sk a hw
        · exact hpk_len.symm ▸ hdisj_w_pk a hw)
    hva hsig hfrozen hns_svc hctx ?_
    ((curve25519_holds hpl).x25519_dh_ok (Nat.le_refl 1808)
      skPtr pkPtr sretPtr .discarded .discarded skBs pkBs Entails.rfl)
    (fun _ => by
      dsimp only [spec, x25519Rfc7748DhCallSpec]
      exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
    (fun _ r hr => by
      dsimp only [spec, x25519Rfc7748DhCallSpec]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact sepConj_elim_left _ _
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  dsimp only [spec, x25519Rfc7748DhCallSpec, roListSep]
  simp only [sepConj_emp]
  exact pure_sepConj_intro_left
    ⟨hx0, hx1, hx8, hsk_len, hpk_len, hsk_bnd, hpk_bnd, hsret_bnd⟩
    (Entails.of_eq (by ac_rfl))

/-! ## 3. Hook 2: `PrivateKey::derive_public_key_bytes` (`stackNeed = 1920`) -/

/-- Writable address footprint of `PrivateKey::derive_public_key_bytes`:
    `stack [sp - 1920, sp) ∪ [sretPtr, sretPtr + 32)`. -/
@[expose] def derivePkWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Bool :=
  stackRange sp 1920 a || inRange sretPtr 32 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libsignal_core::curve::curve25519::PrivateKey::derive_public_key_bytes` (`stackNeed = 1920`). -/
theorem hook_derive_pk_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {skPtr sretPtr : BitVec 64} {skBs : List (BitVec 8)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr derivePublicKeyBytesSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 1920 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = skPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hsk_len : skBs.length = 32)
    (hsk_bnd : skPtr.toNat + 32 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1920#64) 1920)
    (hsret_rw : WritableRange s0.mem sretPtr 32)
    (hsk_rd : ReadableBytes s0.mem frozenDom skPtr skBs)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 1920 a = true → inRange sretPtr 32 a = false)
    (hdisj_w_sk : ∀ a, derivePkWritableDom s0.sp sretPtr a = true → inRange skPtr 32 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : Curve25519Placement pl)
    (hplExtra : ProtocolPlacementExtra pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)) :
    StepReaches Program.pureMem (fun sf =>
      Stage1HookPost (derivePkWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 32 = CryptoGames.RFC7748.x25519Pubkey skBs) s0 := by
  let spec : AbiSpec := x25519PublicFromStaticCallSpec sretPtr skPtr .discarded skBs 1920
  let ctx : SepProp := Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl
  have hpk0 := ((curve25519_holds hpl).montgomery (onExit := fun _ => False) (ctx := ctx)
    (sepConj_elim_left _ _)).sym_x25519_pk_from_static_ok sretPtr skPtr .discarded skBs
  have hpk : AbiCallOk (fun _ => False) (pl.symAddr x25519PublicFromStaticSym) ctx spec .sysv := by
    refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr .discarded skBs)
      (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_) hpk0
    dsimp only [x25519PublicKeyFromSecretSpec, spec, x25519PublicFromStaticCallSpec]
    rw [x25519Pubkey_eq_edBasepoint skBs]; exact Entails.rfl
  have hcall : AbiCallOk (fun _ => False) (pl.symAddr derivePublicKeyBytesSym) ctx spec .sysv :=
    derive_public_key_bytes_sym_ok spec
      (x25519PublicFromStaticCallSpec_frameX16 _ _ _ _ _) hplExtra (sepConj_elim_right _ _) hpk
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, x25519PublicFromStaticCallSpec]; infer_instance
  refine abiCallOk_sret_stepReaches (cap := 1920) (outLen := 32)
    (wDom := derivePkWritableDom s0.sp sretPtr)
    (roSlices := [(skPtr, skBs)]) (spec := spec)
    (fun _ => rfl) hrun hpc hsp16 hsp_ge (Nat.le_refl 1920) (by omega) (by omega)
    (by simp [CryptoGames.RFC7748.x25519Pubkey, CryptoGames.RFC7748.x25519,
      VerifiedLibraries.Common.natToLeBytes])
    hstack_rw hsret_rw hdisj_stack_sret
    (by intro r hr; rcases List.mem_singleton.mp hr with rfl; exact ⟨hsk_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; rcases List.mem_singleton.mp hr with rfl
        exact hsk_len.symm ▸ hdisj_w_sk a hw)
    hva hsig hfrozen hns_svc hctx ?_ hcall
    (fun _ => by dsimp only [spec, x25519PublicFromStaticCallSpec]; exact sepConj_elim_left _ _)
    (fun _ r hr => by
      rcases List.mem_singleton.mp hr with rfl
      dsimp only [spec, x25519PublicFromStaticCallSpec]; exact sepConj_elim_right _ _)
  dsimp only [spec, x25519PublicFromStaticCallSpec, roListSep]
  simp only [sepConj_emp]
  exact pure_sepConj_intro_left ⟨hx8, hx0, hsk_len, hsret_bnd, hsk_bnd⟩ Entails.rfl

/-! ## 4. Hook 3: `PublicKey::verify_signature` (`stackNeed = 9472`, Zero `mallocng` Heap) -/

/-- Address of the 1-byte `sha2::sha512::sha3_hwcap::STORAGE` `.data` global. -/
@[expose] def sha512HwStorageAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id

/-- Minimal SVC-free leaf placement invariants required by `PublicKey::verify_signature`. -/
structure VerifySigLeafPlacement (pl : LinkPlacement) : Prop where
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_getauxval : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id := by decide
  sym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  ven_getauxval_errno : pl.veneerAt getauxvalAtom.id 0x48 = none := by decide
  sym_hwcap :
    pl.symAddr getauxvalHwcapSym =
      pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id := by decide
  ven_hwcap_getauxval :
    pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none := by decide

/-- Construct `VerifySigLeafPlacement pl` from `MuslRustLeavesPlacement pl` and `AesPlacement pl`. -/
theorem VerifySigLeafPlacement.ofMuslAes {pl : LinkPlacement}
    (hmusl : MuslRustLeavesPlacement pl) (haes : AesPlacement pl) :
    VerifySigLeafPlacement pl where
  sym_memcpy := hmusl.sym_memcpy
  sym_memset := hmusl.sym_memset
  sym_getauxval := hmusl.sym_getauxval
  sym_errno_alias := hmusl.sym_errno_alias
  ven_getauxval_errno := hmusl.ven_getauxval_errno
  sym_hwcap := haes.sym_hwcap
  ven_hwcap_getauxval := haes.ven_hwcap_getauxval

/-- Combined placement invariants for `PublicKey::verify_signature`. -/
structure VerifySigPlacement (pl : LinkPlacement) : Prop where
  curve25519 : Curve25519Placement pl := by exact {}
  proto : ProtocolPlacementCore pl := by exact {}
  compress512 : Compress512Placement pl := by exact {}
  leaf : VerifySigLeafPlacement pl := by exact {}

/-- Minimal SVC-free leaf code context (`5` code atoms) needed by `PublicKey::verify_signature`. -/
@[expose] def VerifySigLeafCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded getauxvalAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl ∗
  CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl

instance instSepPersistentVerifySigLeafCtx (pl : LinkPlacement) :
    SepPersistent (VerifySigLeafCtx pl) := by
  unfold VerifySigLeafCtx; infer_instance

/-- Project `VerifySigLeafCtx pl` from `MuslRustLeavesCtx pl` and `getauxval_hwcapAtom`. -/
theorem verifySigLeafCtx_of_muslRustLeaves (pl : LinkPlacement) :
    (MuslRustLeavesCtx pl ∗
      CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl) ⊢
      VerifySigLeafCtx pl := by
  unfold VerifySigLeafCtx MuslRustLeavesCtx MuslAllocDepsCtx
  sep_cancel

/-- Minimal SVC-free loaded `.text`/`.rodata` context for `PublicKey::verify_signature`. -/
@[expose] def VerifySigLoadedCtx (pl : LinkPlacement) : SepProp :=
  Curve25519LoadedCtx pl ∗
  ProtocolCoreCtx pl ∗
  Compress512Ctx pl ∗
  VerifySigLeafCtx pl

instance instSepPersistentVerifySigLoadedCtx (pl : LinkPlacement) :
    SepPersistent (VerifySigLoadedCtx pl) := by
  unfold VerifySigLoadedCtx; infer_instance

/-- Writable address footprint of `PublicKey::verify_signature`:
    `stack [sp - 9472, sp) ∪ {sha512HwStorageAddr pl} ∪ [tpidrEl0 - 0xa4, tpidrEl0 - 0xa0)`. -/
@[expose] def verifySigWritableDom (pl : LinkPlacement) (sp tpidrEl0 : BitVec 64)
    (a : BitVec 64) : Bool :=
  stackRange sp 9472 a || (a == sha512HwStorageAddr pl) || inRange (tpidrEl0 - 0xa4#64) 4 a

private theorem verify_sig_abiCallOk
    {pl : LinkPlacement}
    (hpl : VerifySigPlacement pl)
    (pkPtr msgPtr sigPtr auxvPtr : BitVec 64)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (pairs : List (BitVec 64 × BitVec 64))
    (hauxv_nz : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hauxv_bnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hhw_bit : (lookupAuxvFirst pairs 16#64 &&& 2228224#64) ≠ 0#64) :
    let hwcapInv : SepProp :=
      ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
      ErrnoOwn
    let heap : Nat → Nat → SepProp := fun _ _ => Sha512HwStorageInv pl ∗ hwcapInv
    AbiCallOk (fun _ => False) (pl.symAddr publicKeyVerifySigSym) (VerifySigLoadedCtx pl)
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr .discarded .discarded .discarded pk msgBs sigBs 0 0 9472) .sysv := by
  intro hwcapInv heap
  let ctx : SepProp := VerifySigLoadedCtx pl
  have hc25519_ctx : ctx ⊢ Curve25519LoadedCtx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hcore_ctx : ctx ⊢ ProtocolCoreCtx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hc512_ctx : ctx ⊢ Compress512Ctx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hleaf_ctx : ctx ⊢ VerifySigLeafCtx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hmemcpy : ∀ dq srcBs, AbiCallOk (fun _ => False) (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs hpl.leaf.sym_memcpy)
  have hmemset : AbiCallOk (fun _ => False) (pl.symAddr "memset") ctx memsetUninitSpec :=
    AbiCallOk.mono_ctx (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
      (memset_uninit_sym_ok hpl.leaf.sym_memset)
  have hgetauxval : AbiCallOk (fun _ => False) (pl.symAddr "getauxval") ctx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs) :=
    AbiCallOk.mono_ctx (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
      (getauxval_sym_ok auxvPtr .discarded .discarded pairs
        hpl.leaf.sym_getauxval hpl.leaf.sym_errno_alias hpl.leaf.ven_getauxval_errno)
  have hhwcap_raw : AbiCallOk (fun _ => False) (pl.symAddr getauxvalHwcapSym) ctx
      (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs) := by
    rw [hpl.leaf.sym_hwcap]
    exact getauxval_hwcap_atom_ok
      (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
      hpl.leaf.ven_hwcap_getauxval hgetauxval
  have hhwcap : AbiCallOk (fun _ => False) (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec (lookupAuxvFirst pairs 16#64) 32 hwcapInv hwcapInv) := by
    refine AbiCallOk.conseq (Nat.le_refl 32) (fun _ => ?_) (fun _ _ => ?_) hhwcap_raw
    · dsimp only [hwcapCalleeSpec, getauxvalHwcapSpec, hwcapInv]
      exact pure_sepConj_intro_left ⟨hauxv_nz, hauxv_bnd⟩ Entails.rfl
    · dsimp only [hwcapCalleeSpec, getauxvalHwcapSpec, hwcapInv]
      exact Entails.rfl
  have hsha512 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk (fun _ => False) (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha512CompressSym) ctx
        (sha512CompressBlocksCallSpec 4096 (heap 0 0) stPtr blkPtr dqBlk st n bs) := by
    intro stPtr blkPtr dqBlk st n bs
    by_cases hlen : bs.length = 128 * n
    · have hchunks : CryptoVerification.E2E.chunks128 bs =
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.chunks128 n bs := by
        rw [chunks128_eq_map_range bs, show bs.length / 128 = n by omega]; rfl
      have hc512_raw : AbiCallOk (fun _ => False)
          (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha512CompressSym) ctx
          (compress512HwSpec pl 32 hwcapInv stPtr blkPtr dqBlk st bs n) := by
        change AbiCallOk (fun _ => False) (pl.symAddr compress512Sym) ctx _
        rw [hpl.compress512.sym_compress512]
        exact compress512_hw_atom_ok hpl.compress512 hc512_ctx hhw_bit hhwcap
          stPtr blkPtr dqBlk st bs n
      refine AbiCallOk.conseq (by decide : 256 + Nat.max 48 32 ≤ 4096)
        (fun rb => ?_) (fun _ _ => ?_) hc512_raw
      · dsimp only [sha512CompressBlocksCallSpec, compress512HwSpec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, heap]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hl, _, _, _⟩ =>
          Entails.trans (pure_sepConj_intro_left
            (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 128 * n from
              ⟨hx0, hx1, hx2, hl⟩) Entails.rfl) (by sep_perm)
      · dsimp only [sha512CompressBlocksCallSpec, compress512HwSpec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, heap]
        rw [hchunks]; sep_perm
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [sha512CompressBlocksCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧
          1 ≤ n ∧ n < 2 ^ 57 ∧ bs.length = 128 * n ∧
          stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 64 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4096 ∗ heap 0 0 ∗
            ptsTo stPtr .full (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes st) ∗
            ptsTo blkPtr dqBlk bs))
        (by sep_perm) (Reaches.pure_left fun ⟨_, _, _, _, _, hl, _, _, _⟩ => False.elim (hlen hl))
  have hc25519 := curve25519_holds hpl.curve25519
  exact public_key_verify_sig_sym_ok (Rep := Ed51Rep) heap
    pkPtr msgPtr sigPtr .discarded .discarded .discarded pk msgBs sigBs 0 0 9472
    (Nat.le_refl 9472) hpl.proto hcore_ctx hmemcpy hmemset hsha512
    (fun uPtr sretPtr dqU u sign =>
      hc25519.mont_to_ed_ok (by decide : 2640 ≤ 4096) uPtr sretPtr dqU u sign hc25519_ctx)
    (fun ptPtr sretPtr dq pt P =>
      hc25519.ed_compress_ok (by decide : 1552 ≤ 4096) ptPtr sretPtr dq pt P hc25519_ctx)
    (fun ptPtr sretPtr pt P => hc25519.ed_neg_ok 2048 ptPtr sretPtr pt P hc25519_ctx)
    (fun inPtr sretPtr dq a =>
      hc25519.scalar_wide_ok (by decide : 448 ≤ 4096) inPtr sretPtr dq a hc25519_ctx)
    (fun inPtr sretPtr a =>
      hc25519.scalar_mod_ok (by decide : 192 ≤ 2048) inPtr sretPtr a hc25519_ctx)
    (fun aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b =>
      hc25519.ed_dsmb_ok (by decide : 5008 ≤ 8192) aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b
        hc25519_ctx hmemcpy)
    (hc25519.subtle_black_box_u8_ok hc25519_ctx)

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libsignal_core::curve::PublicKey::verify_signature` (`stackNeed = 9472`, zero `mallocng` heap). -/
theorem hook_verify_sig_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {pkPtr msgPtr sigPtr auxvPtr : BitVec 64}
    {pk : PublicKey} {msgBs sigBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × BitVec 64)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr publicKeyVerifySigSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 9472 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = pkPtr)
    (hx1 : s0.readReg64 Reg.x1 = msgPtr)
    (hx2 : s0.readReg64 Reg.x2 = BitVec.ofNat 64 msgBs.length)
    (hx3 : s0.readReg64 Reg.x3 = sigPtr)
    (hx4 : s0.readReg64 Reg.x4 = BitVec.ofNat 64 sigBs.length)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hmsg_lt : msgBs.length < 2 ^ 61)
    (hsig_lt : sigBs.length < 2 ^ 61)
    (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig_bnd : sigPtr.toNat + sigBs.length ≤ 2 ^ 64)
    (hauxv_nz : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hauxv_bnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hhw_bit : (lookupAuxvFirst pairs 16#64 &&& 2228224#64) ≠ 0#64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 9472#64) 9472)
    (hstorage_rw : WritableRange s0.mem (sha512HwStorageAddr pl) 1)
    (hstorage_val : s0.mem.read8 (sha512HwStorageAddr pl) = 0xff#8 ∨
      s0.mem.read8 (sha512HwStorageAddr pl) = 1#8)
    (herrno_rw : WritableRange s0.mem (s0.tpidrEl0 - 0xa4#64) 4)
    (hpk_rd : ReadableBytes s0.mem frozenDom pkPtr pk.bytes.toList)
    (hmsg_rd : ReadableBytes s0.mem frozenDom msgPtr msgBs)
    (hsig_rd : ReadableBytes s0.mem frozenDom sigPtr sigBs)
    (hlibc_rd : ReadableBytes s0.mem frozenDom (pl.symAddr "__libc" + 8#64) (Arm64.leBytes64 auxvPtr))
    (hauxv_rd : ReadableBytes s0.mem frozenDom auxvPtr (encodeAuxvPairs pairs))
    (hdisj_stack_storage : stackRange s0.sp 9472 (sha512HwStorageAddr pl) = false)
    (hdisj_stack_errno : ∀ a, stackRange s0.sp 9472 a = true → inRange (s0.tpidrEl0 - 0xa4#64) 4 a = false)
    (hdisj_storage_errno : inRange (s0.tpidrEl0 - 0xa4#64) 4 (sha512HwStorageAddr pl) = false)
    (hdisj_w_pk : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a = true → inRange pkPtr 32 a = false)
    (hdisj_w_msg : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a = true → inRange msgPtr msgBs.length a = false)
    (hdisj_w_sig : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a = true → inRange sigPtr sigBs.length a = false)
    (hdisj_w_libc : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a = true → inRange (pl.symAddr "__libc" + 8#64) 8 a = false)
    (hdisj_w_auxv : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a = true → inRange auxvPtr ((pairs.length + 1) * 16) a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : VerifySigPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> VerifySigLoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage1HookPost (verifySigWritableDom pl s0.sp s0.tpidrEl0) s0 sf ∧
      sf.readReg64 Reg.x0 = (if publicKeyVerifySigPure pk msgBs sigBs then 1#64 else 0#64) ∧
      (sf.mem.read8 (sha512HwStorageAddr pl) = 0xff#8 ∨
       sf.mem.read8 (sha512HwStorageAddr pl) = 1#8)) s0 := by
  let storageAddr := sha512HwStorageAddr pl
  let errnoAddr := s0.tpidrEl0 - 0xa4#64
  let libcAuxvAddr := pl.symAddr "__libc" + 8#64
  let rwSlices : List (BitVec 64 × Nat) := [(s0.sp - 9472#64, 9472), (storageAddr, 1), (errnoAddr, 4)]
  let roSlices : List (BitVec 64 × List (BitVec 8)) :=
    [(pkPtr, pk.bytes.toList), (msgPtr, msgBs), (sigPtr, sigBs),
     (libcAuxvAddr, Arm64.leBytes64 auxvPtr), (auxvPtr, encodeAuxvPairs pairs)]
  let hwcapInv : SepProp :=
    ptsToU64 libcAuxvAddr .discarded auxvPtr ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗ ErrnoOwn
  let heap : Nat → Nat → SepProp := fun _ _ => Sha512HwStorageInv pl ∗ hwcapInv
  let spec : AbiSpec :=
    publicKeyVerifySigSpec publicKeyVerifySigPure heap
      pkPtr msgPtr sigPtr .discarded .discarded .discarded pk msgBs sigBs 0 0 9472
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hlibc_len : (Arm64.leBytes64 auxvPtr).length = 8 := by simp [Arm64.leBytes64]
  have hauxv_len : (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 :=
    encodeAuxvPairs_length pairs
  have hwDom : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a = rwListDom rwSlices a := fun a => by
    have h1 : (a == storageAddr) = inRange storageAddr 1 a :=
      Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, inRange_one_iff])
    simp [verifySigWritableDom, rwSlices, rwListDom, stackRange, storageAddr, errnoAddr, h1, Bool.or_assoc]
  have hrw : ∀ r ∈ rwSlices, WritableRange s0.mem r.1 r.2 ∧ r.2 ≤ 2 ^ 64 := by
    intro r hr; simp only [rwSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hstack_rw, by omega⟩
    · exact ⟨hstorage_rw, by omega⟩
    · exact ⟨herrno_rw, by omega⟩
  have hrw_disj : rwSlices.Pairwise
      (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro r hr a hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · cases h1 : inRange storageAddr 1 a with
        | false => rfl
        | true =>
          have ha := (inRange_one_iff storageAddr a).mp h1
          subst ha; change stackRange s0.sp 9472 storageAddr = true at hst
          rw [hdisj_stack_storage] at hst; cases hst
      · exact hdisj_stack_errno a hst
    · intro r hr a hst; rcases List.mem_singleton.mp hr with rfl
      have ha := (inRange_one_iff storageAddr a).mp hst
      subst ha; exact hdisj_storage_errno
  have hro : ∀ r ∈ roSlices, ReadableBytes s0.mem frozenDom r.1 r.2 ∧ r.2.length ≤ 2 ^ 64 := by
    intro r hr; simp only [roSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hpk_rd, by dsimp only; omega⟩
    · exact ⟨hmsg_rd, by dsimp only; omega⟩
    · exact ⟨hsig_rd, by dsimp only; omega⟩
    · exact ⟨hlibc_rd, by dsimp only; omega⟩
    · exact ⟨hauxv_rd, by dsimp only; omega⟩
  have hdisj_wr : ∀ r ∈ roSlices, ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a = true →
      inRange r.1 r.2.length a = false := by
    intro r hr a hw; simp only [roSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hpk_len.symm ▸ hdisj_w_pk a hw
    · exact hdisj_w_msg a hw
    · exact hdisj_w_sig a hw
    · exact hlibc_len.symm ▸ hdisj_w_libc a hw
    · exact hauxv_len.symm ▸ hdisj_w_auxv a hw
  have hbupd :
      ((rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
        |==> (StackBelow s0.sp 9472 ∗ spec.pre (MachineRegs.ofState s0)) := by
    have hst_inv : ptsTo storageAddr .full (s0.mem.readBytes storageAddr 1) ⊢ Sha512HwStorageInv pl := by
      unfold Sha512HwStorageInv
      refine Entails.trans (pure_sepConj_intro_right hstorage_val Entails.rfl) ?_
      exact sepExists_intro (fun b => ptsToU8 storageAddr .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) _
    have herr_inv :
        (tpidrOwn .discarded s0.tpidrEl0 ∗ ptsTo errnoAddr .full (s0.mem.readBytes errnoAddr 4)) ⊢
          ErrnoOwn := by
      rw [← leBytes32_read32_eq_readBytes4 s0.mem errnoAddr]
      unfold ErrnoOwn
      exact Entails.trans
        (sepExists_intro (fun v => tpidrOwn .discarded s0.tpidrEl0 ∗ ptsToU32 errnoAddr .full v) _)
        (sepExists_intro (fun tp => ∃ₛ v, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v)
          s0.tpidrEl0)
    have hrearr :
        ((rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∗ tpidrOwn .discarded s0.tpidrEl0) =
          (ptsTo (s0.sp - 9472#64) .full (s0.mem.readBytes (s0.sp - 9472#64) 9472) ∗
            (ptsTo pkPtr .discarded pk.bytes.toList ∗ ptsTo msgPtr .discarded msgBs ∗
              ptsTo sigPtr .discarded sigBs ∗
              ptsTo storageAddr .full (s0.mem.readBytes storageAddr 1) ∗
              ptsTo libcAuxvAddr .discarded (Arm64.leBytes64 auxvPtr) ∗
              ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
              (tpidrOwn .discarded s0.tpidrEl0 ∗ ptsTo errnoAddr .full (s0.mem.readBytes errnoAddr 4)))) := by
      dsimp only [rwSlices, roSlices, rwListSep, roListSep]; simp only [sepConj_emp]; ac_rfl
    rw [hrearr]
    refine Entails.trans (sepConj_mono_left _ (ptsTo_stack_bupd_stackBelow hsp_ge (readBytes_length s0.mem 9472 (s0.sp - 9472#64)))) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
    dsimp only [spec, publicKeyVerifySigSpec, heap, hwcapInv]
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, hmsg_lt, hsig_lt, hmsg_bnd, hsig_bnd⟩ ?_
    refine sepConj_mono (pure_sepConj_intro_left hpk_bnd Entails.rfl) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hst_inv ?_))
    exact sepConj_mono_right _ (sepConj_mono_right _ herr_inv)
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, publicKeyVerifySigSpec, heap, hwcapInv]
    unfold PublicKeyAt Sha512HwStorageInv ErrnoOwn ptsToU8 ptsToU32 ptsToU64; infer_instance
  have hreach := abiCallOk_slices_stepReaches (cap := 9472) (spec := spec)
    hwDom hrun hpc hsp16 (Nat.le_refl 9472) hva hsig hfrozen hns_svc
    hrw hrw_disj hro hdisj_wr hctx hbupd
    (verify_sig_abiCallOk hpl pkPtr msgPtr sigPtr auxvPtr pk msgBs sigBs pairs
      hauxv_nz hauxv_bnd hhw_bit)
    (fun _ r hr => by
      dsimp only [spec, publicKeyVerifySigSpec, heap, hwcapInv]
      simp only [roSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
      refine Entails.trans (sepConj_elim_right _ _) ?_
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Entails.trans (sepConj_elim_left _ _) (by unfold PublicKeyAt; exact sepConj_elim_right _ _)
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
      · exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
      · exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))
      · exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
            (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))))
  refine stepReaches_mono ?_ hreach
  intro sf ⟨hpost, _, _, _, hrel, hpost_spec⟩
  dsimp only [spec, publicKeyVerifySigSpec, heap, hwcapInv] at hpost_spec
  obtain ⟨hx0_out, hrest⟩ := GroundHoldsAt.pure_sep_elim hpost_spec
  have hstorage_post := hrest.entails (Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))
  unfold Sha512HwStorageInv at hstorage_post
  obtain ⟨b_st, hst_at⟩ := GroundHoldsAt.exists_elim hstorage_post
  obtain ⟨hb_st, hst_pts⟩ := GroundHoldsAt.pure_sep_elim (hst_at.entails (Entails.of_eq (sepConj_comm _ _)))
  have hst_rb : sf.mem.readBytes storageAddr 1 = [b_st] := groundHoldsAt_ptsTo_full_readBytes hrel hst_pts
  have hst_eq : sf.mem.read8 storageAddr = b_st := by simpa [Mem.readBytes] using hst_rb
  exact ⟨hpost, hx0_out, by rwa [hst_eq]⟩

end Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules

end
