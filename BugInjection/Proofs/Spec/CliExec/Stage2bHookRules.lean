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
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.StageHookBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop
import LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top

/-!
# Stage-2b Post-Quantum ML-KEM-768 & Kyber-1024 `StepReaches` Hook Rules (`Stage2bHookRules`)

Concrete `Arm64.State`-level `StepReaches Program.pureMem` hook transition rules for the six
Stage-2b verified post-quantum KEM functions in `libsignal-cli`:

1. `hook_kyber1024_keygen_stepReaches` (`mlkem1024::kyber::generate_key_pair`, `stackNeed = 26736`),
2. `hook_kyber1024_encaps_stepReaches` (`mlkem1024::kyber::encapsulate`, `stackNeed = 34288`),
3. `hook_kyber1024_decaps_stepReaches` (`mlkem1024::kyber::decapsulate`, `stackNeed = 36096`),
4. `hook_mlkem768_from_seed_stepReaches` (`mlkem768::incremental::KeyPairCompressedBytes::from_seed`,
   `stackNeed = 33712`),
5. `hook_mlkem768_encaps1_stepReaches` (`mlkem768::incremental::encapsulate1`, `stackNeed = 18336`),
6. `hook_mlkem768_decaps_stepReaches` (`mlkem768::incremental::decapsulate_compressed_key`,
   `stackNeed = 27088`).
-/

public section

namespace Symbolic.BugInjection.Proofs.CliExec.Stage2bHookRules

open Arm64
open AtomSep (
  AbiSpec Entails MachineRegs SepNoStop SepProp SigStateInvState StackBelow UserVaMappedMem
  bupd_frame_r bupd_mono memPool ptsToU8 ptsToUninit pure_sepConj_intro_left sepConj_elim_left
  sepConj_elim_right sepConj_emp sepConj_mono_left sepConj_mono_right tpidrOwn
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.Arm64.FastExec (
  NoSvcInMem groundHoldsAt_ptsTo_full_readBytes maskMem stepReaches_mono
)
open CryptoGames.MLKEM (
  Kyber1024DecapsTerminates Kyber1024EncapsTerminates Kyber1024KeyGenTerminates
  Mlkem768DecapsTerminates Mlkem768Encaps1Terminates Mlkem768FromSeedTerminates
  kyber1024Decaps kyber1024Encaps kyber1024KeyPair mlkem768Incremental toByteVec
)
open LibsignalBinary.Proofs.Crypto.Spec (
  kyberDecapsSym kyberEncapsSym kyberKeyGenSym mlkemDecapsSym mlkemEncaps1Sym mlkemFromSeedSym
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  KyberKeyGenLoadedCtx KyberKeyGenPlacement kyberKeyGenCallSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTop (kyber1024_keygen_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx Kyber1024Placement)
open LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 (
  kyber1024DecapsulateTermCallSpec kyber1024EncapsulateCallSpec
  kyber1024_decapsulate_term_sym_ok kyber1024_encapsulate_sym_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (FromSeedLoadedCtx FromSeedPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop (
  mlkemFromSeedCallSpec mlkem_from_seed_call_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (Encaps1LoadedCtx Encaps1Placement)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn mlkemEncaps1CallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top (mlkem_encaps1_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (Decaps768LoadedCtx Decaps768Placement)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (mlKemDecapsCallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top (mlkem768_decapsulate_term_sym_ok)
open Symbolic.BugInjection.Proofs.CliExec.StageHookBase (
  StageHookPost abiCallOk_slices_stepReaches abiCallOk_sret_stepReaches bupd_sep_pair
  ptsTo_stack_bupd_stackBelow ptsTo_uninit_of_readBytes readBytes_length roListSep rwListDom
  rwListSep
)

/-! ## 1. Shared Predicates, `Stage2bHookPost`, & Length Lemmas -/

export Symbolic.BugInjection.Proofs.CliExec.StageHookBase (
  inRange stackRange WritableRange ReadableBytes
  inRange_eq_true_iff inRange_eq_false_iff inRange_one_iff inRange_iff_noWrap stackRange_iff
)

/-- Common `Arm64.State`-level post-state invariants guaranteed by all Stage-2b verified
    post-quantum KEM hook transitions returning to `x30`. -/
abbrev Stage2bHookPost (writableDom : BitVec 64 → Bool) (s0 sf : State) : Prop :=
  StageHookPost writableDom (s0.readReg64 Reg.x30) s0 sf

private theorem toByteVec_toList_length (n : Nat) (bs : List (BitVec 8)) :
    (toByteVec n bs).toList.length = n := by
  simp [toByteVec]

private theorem kyber1024KeyPair_len (seed64 : List (BitVec 8)) :
    (kyber1024KeyPair seed64).1.length = 1568 ∧ (kyber1024KeyPair seed64).2.length = 3168 := by
  unfold kyber1024KeyPair
  generalize CryptoGames.MLKEM.kyber1024KeyPairWith CryptoGames.MLKEM.sampleNtt
    (toByteVec 64 seed64).toList = p
  rcases p with ⟨pk, sk⟩
  dsimp only
  exact ⟨toByteVec_toList_length 1568 pk, toByteVec_toList_length 3168 sk⟩

private theorem kyber1024Encaps_len (pk rand : List (BitVec 8)) :
    (kyber1024Encaps pk rand).1.length = 1568 ∧ (kyber1024Encaps pk rand).2.length = 32 := by
  unfold kyber1024Encaps
  generalize CryptoGames.MLKEM.kyber1024EncapsWith CryptoGames.MLKEM.sampleNtt pk rand = p
  rcases p with ⟨ct, ss⟩
  dsimp only
  exact ⟨toByteVec_toList_length 1568 ct, toByteVec_toList_length 32 ss⟩

private theorem kyber1024Decaps_len (sk ct : List (BitVec 8)) :
    (kyber1024Decaps sk ct).length = 32 := by
  unfold kyber1024Decaps; exact toByteVec_toList_length 32 _

/-! ## 2. Hook 1: `mlkem1024::kyber::generate_key_pair` (`stackNeed = 26736`) -/

/-- Writable address footprint of `mlkem1024::kyber::generate_key_pair`:
    `stack [sp - 26736, sp) ∪ [sretPtr, sretPtr + 4736)`. -/
@[expose] def kyber1024KeygenWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Bool :=
  stackRange sp 26736 a || inRange sretPtr 4736 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libcrux_ml_kem::mlkem1024::kyber::generate_key_pair` (`stackNeed = 26736`). -/
theorem hook_kyber1024_keygen_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {seedPtr sretPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr kyberKeyGenSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 26736 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = seedPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hterm : Kyber1024KeyGenTerminates seed)
    (hseed_bnd : seedPtr.toNat + 64 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 4736 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 26736#64) 26736)
    (hsret_rw : WritableRange s0.mem sretPtr 4736)
    (hseed_rd : ReadableBytes s0.mem frozenDom seedPtr seed.toList)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 26736 a = true → inRange sretPtr 4736 a = false)
    (hdisj_w_seed : ∀ a, kyber1024KeygenWritableDom s0.sp sretPtr a = true → inRange seedPtr 64 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : KyberKeyGenPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> KyberKeyGenLoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      let (pk, sk) := kyber1024KeyPair seed.toList
      Stage2bHookPost (kyber1024KeygenWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 4736 = sk ++ pk) s0 := by
  let spec : AbiSpec := kyberKeyGenCallSpec sretPtr seedPtr .discarded seed 26736
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, kyberKeyGenCallSpec]; infer_instance
  have hSeed_len : seed.toList.length = 64 := seed.2
  have hkp_lens := kyber1024KeyPair_len seed.toList
  rcases hkp : kyber1024KeyPair seed.toList with ⟨pk, sk⟩
  rw [hkp] at hkp_lens
  refine abiCallOk_sret_stepReaches (cap := 26736) (outLen := 4736)
    (wDom := kyber1024KeygenWritableDom s0.sp sretPtr)
    (roSlices := [(seedPtr, seed.toList)]) (outBs := sk ++ pk) (spec := spec)
    (fun _ => rfl) hrun hpc hsp16 hsp_ge (Nat.le_refl 26736) (by omega) (by omega)
    (by rw [List.length_append, hkp_lens.2, hkp_lens.1])
    hstack_rw hsret_rw hdisj_stack_sret
    (by intro r hr; rcases List.mem_singleton.mp hr with rfl; exact ⟨hseed_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; rcases List.mem_singleton.mp hr with rfl
        exact hSeed_len.symm ▸ hdisj_w_seed a hw)
    hva hsig hfrozen hns_svc hctx ?_
    (kyber1024_keygen_call_ok hpl Entails.rfl sretPtr seedPtr .discarded seed 26736 (Nat.le_refl 26736))
    (fun _ => by dsimp only [spec, kyberKeyGenCallSpec]; rw [hkp]; exact sepConj_elim_left _ _)
    (fun _ r hr => by
      rcases List.mem_singleton.mp hr with rfl
      dsimp only [spec, kyberKeyGenCallSpec]; rw [hkp]; exact sepConj_elim_right _ _)
  dsimp only [spec, kyberKeyGenCallSpec, roListSep]
  simp only [sepConj_emp]
  exact pure_sepConj_intro_left ⟨hx8, hx0, hterm, hseed_bnd, hsret_bnd⟩ Entails.rfl

/-! ## 3. Hook 2: `mlkem1024::kyber::encapsulate` (`stackNeed = 34288`) -/

/-- Writable address footprint of `mlkem1024::kyber::encapsulate`:
    `stack [sp - 34288, sp) ∪ [sretPtr, sretPtr + 1600)`. -/
@[expose] def kyber1024EncapsWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Bool :=
  stackRange sp 34288 a || inRange sretPtr 1600 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libcrux_ml_kem::mlkem1024::kyber::encapsulate` (`stackNeed = 34288`). -/
theorem hook_kyber1024_encaps_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {pkPtr coinsPtr sretPtr : BitVec 64} {pkBs coinsBs : List (BitVec 8)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr kyberEncapsSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 34288 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = pkPtr)
    (hx1 : s0.readReg64 Reg.x1 = coinsPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hpk_len : pkBs.length = 1568)
    (hcoins_len : coinsBs.length = 32)
    (hterm : Kyber1024EncapsTerminates pkBs)
    (hpk_bnd : pkPtr.toNat + 1568 ≤ 2 ^ 64)
    (hcoins_bnd : coinsPtr.toNat + 32 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 1600 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 34288#64) 34288)
    (hsret_rw : WritableRange s0.mem sretPtr 1600)
    (hpk_rd : ReadableBytes s0.mem frozenDom pkPtr pkBs)
    (hcoins_rd : ReadableBytes s0.mem frozenDom coinsPtr coinsBs)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 34288 a = true → inRange sretPtr 1600 a = false)
    (hdisj_w_pk : ∀ a, kyber1024EncapsWritableDom s0.sp sretPtr a = true → inRange pkPtr 1568 a = false)
    (hdisj_w_coins : ∀ a, kyber1024EncapsWritableDom s0.sp sretPtr a = true → inRange coinsPtr 32 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : Kyber1024Placement pl)
    (hkeccak : KeccakNeonPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> Kyber1024LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      let (ct, ss) := kyber1024Encaps pkBs coinsBs
      Stage2bHookPost (kyber1024EncapsWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 1600 = ct ++ ss) s0 := by
  let spec : AbiSpec :=
    kyber1024EncapsulateCallSpec sretPtr pkPtr coinsPtr .discarded .discarded pkBs coinsBs 34288
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, kyber1024EncapsulateCallSpec]; infer_instance
  have henc_lens := kyber1024Encaps_len pkBs coinsBs
  rcases henc : kyber1024Encaps pkBs coinsBs with ⟨ct, ss⟩
  rw [henc] at henc_lens
  refine abiCallOk_sret_stepReaches (cap := 34288) (outLen := 1600)
    (wDom := kyber1024EncapsWritableDom s0.sp sretPtr)
    (roSlices := [(pkPtr, pkBs), (coinsPtr, coinsBs)]) (outBs := ct ++ ss) (spec := spec)
    (fun _ => rfl) hrun hpc hsp16 hsp_ge (Nat.le_refl 34288) (by omega) (by omega)
    (by rw [List.length_append, henc_lens.1, henc_lens.2])
    hstack_rw hsret_rw hdisj_stack_sret
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hpk_rd, by dsimp only; omega⟩
        · exact ⟨hcoins_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hpk_len.symm ▸ hdisj_w_pk a hw
        · exact hcoins_len.symm ▸ hdisj_w_coins a hw)
    hva hsig hfrozen hns_svc hctx ?_
    (kyber1024_encapsulate_sym_ok hpl hkeccak Entails.rfl sretPtr pkPtr coinsPtr
      .discarded .discarded pkBs coinsBs 34288 (Nat.le_refl 34288))
    (fun _ => by dsimp only [spec, kyber1024EncapsulateCallSpec]; rw [henc]; exact sepConj_elim_left _ _)
    (fun _ r hr => by
      dsimp only [spec, kyber1024EncapsulateCallSpec]; rw [henc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  dsimp only [spec, kyber1024EncapsulateCallSpec, roListSep]
  simp only [sepConj_emp]
  exact pure_sepConj_intro_left
    ⟨hx8, hx0, hx1, hpk_len, hcoins_len, hterm, hpk_bnd, hcoins_bnd, hsret_bnd⟩
    (Entails.of_eq (by ac_rfl))

/-! ## 4. Hook 3: `mlkem1024::kyber::decapsulate` (`stackNeed = 36096`) -/

/-- Writable address footprint of `mlkem1024::kyber::decapsulate`:
    `stack [sp - 36096, sp) ∪ [sretPtr, sretPtr + 32)`. -/
@[expose] def kyber1024DecapsWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Bool :=
  stackRange sp 36096 a || inRange sretPtr 32 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libcrux_ml_kem::mlkem1024::kyber::decapsulate` (`stackNeed = 36096`). -/
theorem hook_kyber1024_decaps_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {dkPtr ctPtr sretPtr : BitVec 64} {dkBs ctBs : List (BitVec 8)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr kyberDecapsSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 36096 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = dkPtr)
    (hx1 : s0.readReg64 Reg.x1 = ctPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hdk_len : dkBs.length = 3168)
    (hct_len : ctBs.length = 1568)
    (hterm : Kyber1024DecapsTerminates dkBs)
    (hdk_bnd : dkPtr.toNat + 3168 ≤ 2 ^ 64)
    (hct_bnd : ctPtr.toNat + 1568 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 36096#64) 36096)
    (hsret_rw : WritableRange s0.mem sretPtr 32)
    (hdk_rd : ReadableBytes s0.mem frozenDom dkPtr dkBs)
    (hct_rd : ReadableBytes s0.mem frozenDom ctPtr ctBs)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 36096 a = true → inRange sretPtr 32 a = false)
    (hdisj_w_dk : ∀ a, kyber1024DecapsWritableDom s0.sp sretPtr a = true → inRange dkPtr 3168 a = false)
    (hdisj_w_ct : ∀ a, kyber1024DecapsWritableDom s0.sp sretPtr a = true → inRange ctPtr 1568 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : Kyber1024Placement pl)
    (hkeccak : KeccakNeonPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> Kyber1024LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage2bHookPost (kyber1024DecapsWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 32 = kyber1024Decaps dkBs ctBs) s0 := by
  let spec : AbiSpec :=
    kyber1024DecapsulateTermCallSpec 36096 dkPtr ctPtr sretPtr .discarded .discarded dkBs ctBs
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, kyber1024DecapsulateTermCallSpec]; infer_instance
  refine abiCallOk_sret_stepReaches (cap := 36096) (outLen := 32)
    (wDom := kyber1024DecapsWritableDom s0.sp sretPtr)
    (roSlices := [(dkPtr, dkBs), (ctPtr, ctBs)]) (spec := spec)
    (fun _ => rfl) hrun hpc hsp16 hsp_ge (Nat.le_refl 36096) (by omega) (by omega)
    (kyber1024Decaps_len dkBs ctBs)
    hstack_rw hsret_rw hdisj_stack_sret
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hdk_rd, by dsimp only; omega⟩
        · exact ⟨hct_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hdk_len.symm ▸ hdisj_w_dk a hw
        · exact hct_len.symm ▸ hdisj_w_ct a hw)
    hva hsig hfrozen hns_svc hctx ?_
    (kyber1024_decapsulate_term_sym_ok hpl hkeccak Entails.rfl 36096 dkPtr ctPtr sretPtr
      .discarded .discarded dkBs ctBs (Nat.le_refl 36096))
    (fun _ => by
      dsimp only [spec, kyber1024DecapsulateTermCallSpec]
      exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
    (fun _ r hr => by
      dsimp only [spec, kyber1024DecapsulateTermCallSpec]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact sepConj_elim_left _ _
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  dsimp only [spec, kyber1024DecapsulateTermCallSpec, roListSep]
  simp only [sepConj_emp]
  exact pure_sepConj_intro_left
    ⟨hx0, hx1, hx8, hdk_len, hct_len, hterm, hdk_bnd, hct_bnd, hsret_bnd⟩
    (Entails.of_eq (by ac_rfl))

/-! ## 5. Hook 4: `mlkem768::incremental::KeyPairCompressedBytes::from_seed` (`stackNeed = 33712`) -/

/-- Writable address footprint of `mlkem768::incremental::KeyPairCompressedBytes::from_seed`:
    `stack [sp - 33712, sp) ∪ [sretPtr, sretPtr + 2400)`. -/
@[expose] def mlkem768FromSeedWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Bool :=
  stackRange sp 33712 a || inRange sretPtr 2400 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libcrux_ml_kem::mlkem768::incremental::KeyPairCompressedBytes::from_seed`
    (`stackNeed = 33712`). -/
theorem hook_mlkem768_from_seed_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {seedPtr sretPtr : BitVec 64} {seed : List.Vector (BitVec 8) 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr mlkemFromSeedSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 33712 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = seedPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hterm : Mlkem768FromSeedTerminates seed)
    (hseed_bnd : seedPtr.toNat + 64 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 2400 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 33712#64) 33712)
    (hsret_rw : WritableRange s0.mem sretPtr 2400)
    (hseed_rd : ReadableBytes s0.mem frozenDom seedPtr seed.toList)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 33712 a = true → inRange sretPtr 2400 a = false)
    (hdisj_w_seed : ∀ a, mlkem768FromSeedWritableDom s0.sp sretPtr a = true → inRange seedPtr 64 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : FromSeedPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> FromSeedLoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage2bHookPost (mlkem768FromSeedWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 2400 = (mlkem768Incremental.keyPair seed).toList) s0 := by
  let spec : AbiSpec :=
    mlkemFromSeedCallSpec mlkem768Incremental seedPtr sretPtr .discarded seed 33712
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, mlkemFromSeedCallSpec]; infer_instance
  have hSeed_len : seed.toList.length = 64 := seed.2
  refine abiCallOk_sret_stepReaches (cap := 33712) (outLen := 2400)
    (wDom := mlkem768FromSeedWritableDom s0.sp sretPtr)
    (roSlices := [(seedPtr, seed.toList)]) (spec := spec)
    (fun _ => rfl) hrun hpc hsp16 hsp_ge (Nat.le_refl 33712) (by omega) (by omega)
    (mlkem768Incremental.keyPair seed).2
    hstack_rw hsret_rw hdisj_stack_sret
    (by intro r hr; rcases List.mem_singleton.mp hr with rfl; exact ⟨hseed_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; rcases List.mem_singleton.mp hr with rfl
        exact hSeed_len.symm ▸ hdisj_w_seed a hw)
    hva hsig hfrozen hns_svc hctx ?_
    (mlkem_from_seed_call_ok hpl Entails.rfl seedPtr sretPtr .discarded seed 33712 (Nat.le_refl 33712))
    (fun _ => by dsimp only [spec, mlkemFromSeedCallSpec]; exact sepConj_elim_left _ _)
    (fun _ r hr => by
      rcases List.mem_singleton.mp hr with rfl
      dsimp only [spec, mlkemFromSeedCallSpec]; exact sepConj_elim_right _ _)
  dsimp only [spec, mlkemFromSeedCallSpec, roListSep]
  simp only [sepConj_emp]
  exact pure_sepConj_intro_left ⟨hx0, hx8, hterm, hseed_bnd, hsret_bnd⟩ Entails.rfl

/-! ## 6. Hook 5: `mlkem768::incremental::encapsulate1` (`stackNeed = 18336`) -/

/-- Writable address footprint of `mlkem768::incremental::encapsulate1`:
    `stack [sp - 18336, sp) ∪ [esPtr, esPtr + 2080) ∪ [ssPtr, ssPtr + 32) ∪ [sretPtr, sretPtr + 961)`. -/
@[expose] def mlkem768Encaps1WritableDom (sp esPtr ssPtr sretPtr : BitVec 64)
    (a : BitVec 64) : Bool :=
  stackRange sp 18336 a || inRange esPtr 2080 a || inRange ssPtr 32 a || inRange sretPtr 961 a

/-- Output-memory postcondition of `mlkem768::incremental::encapsulate1`. -/
@[expose] def Mlkem768Encaps1MemPost (m : Memory) (esPtr ssPtr sretPtr : BitVec 64)
    (res : Option (List.Vector (BitVec 8) 960 × List.Vector (BitVec 8) 2080 ×
      List.Vector (BitVec 8) 32)) : Prop :=
  match res with
  | some (ct1, es, ss) =>
    m.readBytes sretPtr 961 = [0#8] ++ ct1.toList ∧
    m.readBytes esPtr 2080 = es.toList ∧
    m.readBytes ssPtr 32 = ss.toList
  | none =>
    m.read8 sretPtr = 1#8

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libcrux_ml_kem::mlkem768::incremental::encapsulate1` (`stackNeed = 18336`). -/
theorem hook_mlkem768_encaps1_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64}
    {hdr : List (BitVec 8)} {rand : List.Vector (BitVec 8) 32}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr mlkemEncaps1Sym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 18336 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = hdrPtr)
    (hx1 : s0.readReg64 Reg.x1 = BitVec.ofNat 64 hdr.length)
    (hx2 : s0.readReg64 Reg.x2 = randPtr)
    (hx3 : s0.readReg64 Reg.x3 = esPtr)
    (hx4 : s0.readReg64 Reg.x4 = 2080#64)
    (hx5 : s0.readReg64 Reg.x5 = ssPtr)
    (hx6 : s0.readReg64 Reg.x6 = 32#64)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hterm : Mlkem768Encaps1Terminates hdr)
    (hhdr_lt : hdr.length < 2 ^ 64)
    (hhdr_bnd : hdrPtr.toNat + hdr.length ≤ 2 ^ 64)
    (hrand_bnd : randPtr.toNat + 32 ≤ 2 ^ 64)
    (hes_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hss_bnd : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 961 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 18336#64) 18336)
    (hes_rw : WritableRange s0.mem esPtr 2080)
    (hss_rw : WritableRange s0.mem ssPtr 32)
    (hsret_rw : WritableRange s0.mem sretPtr 961)
    (hhdr_rd : ReadableBytes s0.mem frozenDom hdrPtr hdr)
    (hrand_rd : ReadableBytes s0.mem frozenDom randPtr rand.toList)
    (hdisj_stack_es : ∀ a, stackRange s0.sp 18336 a = true → inRange esPtr 2080 a = false)
    (hdisj_stack_ss : ∀ a, stackRange s0.sp 18336 a = true → inRange ssPtr 32 a = false)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 18336 a = true → inRange sretPtr 961 a = false)
    (hdisj_es_ss : ∀ a, inRange esPtr 2080 a = true → inRange ssPtr 32 a = false)
    (hdisj_es_sret : ∀ a, inRange esPtr 2080 a = true → inRange sretPtr 961 a = false)
    (hdisj_ss_sret : ∀ a, inRange ssPtr 32 a = true → inRange sretPtr 961 a = false)
    (hdisj_w_hdr : ∀ a, mlkem768Encaps1WritableDom s0.sp esPtr ssPtr sretPtr a = true →
      inRange hdrPtr hdr.length a = false)
    (hdisj_w_rand : ∀ a, mlkem768Encaps1WritableDom s0.sp esPtr ssPtr sretPtr a = true →
      inRange randPtr 32 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : Encaps1Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> Encaps1LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage2bHookPost (mlkem768Encaps1WritableDom s0.sp esPtr ssPtr sretPtr) s0 sf ∧
      Mlkem768Encaps1MemPost sf.mem esPtr ssPtr sretPtr
        (mlkem768Incremental.encaps1 hdr rand)) s0 := by
  let rwSlices : List (BitVec 64 × Nat) :=
    [(s0.sp - 18336#64, 18336), (esPtr, 2080), (ssPtr, 32), (sretPtr, 961)]
  let roSlices : List (BitVec 64 × List (BitVec 8)) := [(hdrPtr, hdr), (randPtr, rand.toList)]
  let spec : AbiSpec :=
    mlkemEncaps1CallSpec mlkem768Incremental
      hdrPtr randPtr esPtr ssPtr sretPtr .discarded .discarded hdr rand 18336
  have hRand_len : rand.toList.length = 32 := rand.2
  have hwDom : ∀ a, mlkem768Encaps1WritableDom s0.sp esPtr ssPtr sretPtr a = rwListDom rwSlices a :=
    fun a => by simp [mlkem768Encaps1WritableDom, rwSlices, rwListDom, stackRange, Bool.or_assoc]
  have hrw : ∀ r ∈ rwSlices, WritableRange s0.mem r.1 r.2 ∧ r.2 ≤ 2 ^ 64 := by
    intro r hr; simp only [rwSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨hstack_rw, by omega⟩
    · exact ⟨hes_rw, by omega⟩
    · exact ⟨hss_rw, by omega⟩
    · exact ⟨hsret_rw, by omega⟩
  have hrw_disj : rwSlices.Pairwise
      (fun r1 r2 => ∀ a, inRange r1.1 r1.2 a = true → inRange r2.1 r2.2 a = false) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_singleton _ _⟩⟩⟩
    · intro r hr a hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hdisj_stack_es a hst
      · exact hdisj_stack_ss a hst
      · exact hdisj_stack_sret a hst
    · intro r hr a hes; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hdisj_es_ss a hes
      · exact hdisj_es_sret a hes
    · intro r hr a hss; rcases List.mem_singleton.mp hr with rfl
      exact hdisj_ss_sret a hss
  have hbupd :
      ((rwListSep s0.mem rwSlices ∗ roListSep roSlices) ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
        |==> (StackBelow s0.sp 18336 ∗ spec.pre (MachineRegs.ofState s0)) := by
    refine Entails.trans (sepConj_elim_left _ _) ?_
    dsimp only [rwSlices, roSlices, rwListSep, roListSep, spec, mlkemEncaps1CallSpec]
    simp only [sepConj_emp]
    have hstep_w := bupd_sep_pair
      (ptsTo_stack_bupd_stackBelow hsp_ge (readBytes_length s0.mem 18336 (s0.sp - 18336#64)))
      (bupd_sep_pair (ptsTo_uninit_of_readBytes s0.mem esPtr 2080)
        (bupd_sep_pair (ptsTo_uninit_of_readBytes s0.mem ssPtr 32)
          (ptsTo_uninit_of_readBytes s0.mem sretPtr 961)))
    refine Entails.trans (sepConj_mono_left _ hstep_w) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8,
        hterm, hhdr_lt, hhdr_bnd, hrand_bnd, hes_bnd, hss_bnd, hsret_bnd⟩ Entails.rfl))
    exact Entails.of_eq (by ac_rfl)
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, mlkemEncaps1CallSpec]
    cases mlkem768Incremental.encaps1 hdr rand with
    | none => dsimp only [MlkemEncaps1OutOwn, ptsToU8, ptsToUninit]; infer_instance
    | some out => rcases out with ⟨_, _, _⟩; dsimp only [MlkemEncaps1OutOwn, ptsToU8]; infer_instance
  have hreach := abiCallOk_slices_stepReaches (cap := 18336) (spec := spec)
    hwDom hrun hpc hsp16 (Nat.le_refl 18336) hva hsig hfrozen hns_svc hrw hrw_disj
    (by intro r hr; simp only [roSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hhdr_rd, by dsimp only; omega⟩
        · exact ⟨hrand_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; simp only [roSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hdisj_w_hdr a hw
        · exact hRand_len.symm ▸ hdisj_w_rand a hw)
    hctx hbupd
    (mlkem_encaps1_call_ok (fun _ => False) hpl hdrPtr randPtr esPtr ssPtr sretPtr
      .discarded .discarded hdr rand 18336 (Nat.le_refl 18336))
    (fun _ r hr => by
      dsimp only [spec, mlkemEncaps1CallSpec]
      simp only [roSlices, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  refine stepReaches_mono ?_ hreach
  intro sf ⟨hpost, _, _, _, hrel, hpost_spec⟩
  have hout_post := hpost_spec.entails (sepConj_elim_left _ _)
  refine ⟨hpost, ?_⟩
  cases hres : mlkem768Incremental.encaps1 hdr rand with
  | none =>
    rw [hres] at hout_post
    dsimp only [MlkemEncaps1OutOwn, ptsToU8] at hout_post
    have htag_rb : sf.mem.readBytes sretPtr 1 = [1#8] :=
      groundHoldsAt_ptsTo_full_readBytes hrel (hout_post.entails (sepConj_elim_left _ _))
    dsimp only [Mlkem768Encaps1MemPost]
    simpa [Mem.readBytes] using htag_rb
  | some out =>
    rcases out with ⟨ct1, es, ss⟩
    rw [hres] at hout_post
    dsimp only [MlkemEncaps1OutOwn, ptsToU8] at hout_post
    have htag_rb : sf.mem.readBytes sretPtr 1 = [0#8] :=
      groundHoldsAt_ptsTo_full_readBytes hrel (hout_post.entails (sepConj_elim_left _ _))
    have htag_eq : sf.mem.read8 sretPtr = 0#8 := by simpa [Mem.readBytes] using htag_rb
    have hct1_rb : sf.mem.readBytes (sretPtr + 1#64) 960 = ct1.toList := by
      have h := groundHoldsAt_ptsTo_full_readBytes hrel
        (hout_post.entails (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
      have hl : ct1.toList.length = 960 := ct1.2; rwa [hl] at h
    have hes_rb : sf.mem.readBytes esPtr 2080 = es.toList := by
      have h := groundHoldsAt_ptsTo_full_readBytes hrel
        (hout_post.entails (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))
      have hl : es.toList.length = 2080 := es.2; rwa [hl] at h
    have hss_rb : sf.mem.readBytes ssPtr 32 = ss.toList := by
      have h := groundHoldsAt_ptsTo_full_readBytes hrel
        (hout_post.entails (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))))
      have hl : ss.toList.length = 32 := ss.2; rwa [hl] at h
    refine ⟨?_, hes_rb, hss_rb⟩
    change sf.mem.read8 sretPtr :: sf.mem.readBytes (sretPtr + 1#64) 960 = 0#8 :: ct1.toList
    rw [htag_eq, hct1_rb]

/-! ## 7. Hook 6: `mlkem768::incremental::decapsulate_compressed_key` (`stackNeed = 27088`) -/

/-- Writable address footprint of `mlkem768::incremental::decapsulate_compressed_key`:
    `stack [sp - 27088, sp) ∪ [sretPtr, sretPtr + 32)`. -/
@[expose] def mlkem768DecapsWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Bool :=
  stackRange sp 27088 a || inRange sretPtr 32 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libcrux_ml_kem::mlkem768::incremental::decapsulate_compressed_key` (`stackNeed = 27088`). -/
theorem hook_mlkem768_decaps_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64}
    {dkVec : List.Vector (BitVec 8) 2400}
    {ct1Vec : List.Vector (BitVec 8) 960}
    {ct2Vec : List.Vector (BitVec 8) 128}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr mlkemDecapsSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 27088 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = dkPtr)
    (hx1 : s0.readReg64 Reg.x1 = ct1Ptr)
    (hx2 : s0.readReg64 Reg.x2 = ct2Ptr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hterm : Mlkem768DecapsTerminates dkVec)
    (hdk_bnd : dkPtr.toNat + 2400 ≤ 2 ^ 64)
    (hct1_bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64)
    (hct2_bnd : ct2Ptr.toNat + 128 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 27088#64) 27088)
    (hsret_rw : WritableRange s0.mem sretPtr 32)
    (hdk_rd : ReadableBytes s0.mem frozenDom dkPtr dkVec.toList)
    (hct1_rd : ReadableBytes s0.mem frozenDom ct1Ptr ct1Vec.toList)
    (hct2_rd : ReadableBytes s0.mem frozenDom ct2Ptr ct2Vec.toList)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 27088 a = true → inRange sretPtr 32 a = false)
    (hdisj_w_dk : ∀ a, mlkem768DecapsWritableDom s0.sp sretPtr a = true → inRange dkPtr 2400 a = false)
    (hdisj_w_ct1 : ∀ a, mlkem768DecapsWritableDom s0.sp sretPtr a = true → inRange ct1Ptr 960 a = false)
    (hdisj_w_ct2 : ∀ a, mlkem768DecapsWritableDom s0.sp sretPtr a = true → inRange ct2Ptr 128 a = false)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hpl : Decaps768Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> Decaps768LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage2bHookPost (mlkem768DecapsWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 32 = (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).toList) s0 := by
  let spec : AbiSpec :=
    mlKemDecapsCallSpec mlkem768Incremental 27088 dkPtr ct1Ptr ct2Ptr sretPtr
      .discarded .discarded .discarded dkVec ct1Vec ct2Vec
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, mlKemDecapsCallSpec]; infer_instance
  have hDk_len : dkVec.toList.length = 2400 := dkVec.2
  have hCt1_len : ct1Vec.toList.length = 960 := ct1Vec.2
  have hCt2_len : ct2Vec.toList.length = 128 := ct2Vec.2
  refine abiCallOk_sret_stepReaches (cap := 27088) (outLen := 32)
    (wDom := mlkem768DecapsWritableDom s0.sp sretPtr)
    (roSlices := [(dkPtr, dkVec.toList), (ct1Ptr, ct1Vec.toList), (ct2Ptr, ct2Vec.toList)])
    (spec := spec) (fun _ => rfl) hrun hpc hsp16 hsp_ge (Nat.le_refl 27088) (by omega) (by omega)
    (mlkem768Incremental.decaps dkVec ct1Vec ct2Vec).2
    hstack_rw hsret_rw hdisj_stack_sret
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hdk_rd, by dsimp only; omega⟩
        · exact ⟨hct1_rd, by dsimp only; omega⟩
        · exact ⟨hct2_rd, by dsimp only; omega⟩)
    (by intro r hr a hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hDk_len.symm ▸ hdisj_w_dk a hw
        · exact hCt1_len.symm ▸ hdisj_w_ct1 a hw
        · exact hCt2_len.symm ▸ hdisj_w_ct2 a hw)
    hva hsig hfrozen hns_svc hctx ?_
    (mlkem768_decapsulate_term_sym_ok hpl Entails.rfl 27088 dkPtr ct1Ptr ct2Ptr sretPtr
      .discarded .discarded .discarded dkVec ct1Vec ct2Vec hterm (Nat.le_refl 27088))
    (fun _ => by
      dsimp only [spec, mlKemDecapsCallSpec]
      exact Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
    (fun _ r hr => by
      dsimp only [spec, mlKemDecapsCallSpec]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact sepConj_elim_left _ _
      · exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
      · exact Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  dsimp only [spec, mlKemDecapsCallSpec, roListSep]
  simp only [sepConj_emp]
  exact pure_sepConj_intro_left
    ⟨hx0, hx1, hx2, hx8, hdk_bnd, hct1_bnd, hct2_bnd, hsret_bnd⟩
    (Entails.of_eq (by ac_rfl))

end Symbolic.BugInjection.Proofs.CliExec.Stage2bHookRules

end
