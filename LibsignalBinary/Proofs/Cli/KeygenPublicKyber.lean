/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.ParseFmt1
import LibsignalBinary.Proofs.Cli.ParseFmt2
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `PublicFiles::kyber_pre_key` Pooled Proof & `CliKeygenAtomContracts` Assembly (`Cli.KeygenPublicKyber`)

Proves `cli_pub_kyber_pre_key_deser_atom_ok` (`140` insns) and its `0-sorry` symbol wrapper over
full-range `.gib2` `DeserHeap0`, plus `0-sorry` assembly `cli_keygen_atom_contracts_of_parts` (`C11`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPublicKyber

open Arm64 (leBytes32 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName AbiSpec AbiCallOk Reaches MachineRegs
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add bupd_intro sepExists_intro
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (le32)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes SignedPreKeyRecordStructureOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.IoDefs (reaches_inspect_regs)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  kemPublicKeyLengthSym kemPublicKeyLengthSpec
  kemPublicKeyLengthSpec_frameX16 kemPublicKeyLengthSpec_frameX30
  decimalBytes_le_nine decimalBytes_gt_nine
  decimalBytes_length_pos decimalBytes_u32_length_le_ten
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliExactByteVecOwn_to_vec
  ofNat64_ne_zero ofNat64_add ofNat64_sub
  readSlice_leBytes64_pair ldp_pair_fst ldp_pair_snd
  reaches_pull_pure_4 name_alloc_ptr pack_exact_sret ptsTo_opt_merge
)
open LibsignalBinary.Proofs.Cli.ParseFmt1 (exists_eq_of_ne)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  bit63_false_of_lt_pow63 reaches_mat_uninit
  readSlice_8_leBytes64_pair word64_leBytes64 le128_w128_pair le128_append64
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  reaches_forget_pair16 reaches_forget_vec_data
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresLoadedCtx CliStoresCodeCtxPart1)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliEncodeVarintAtom cliSpkEncodeToVecAtom cliKyberPreKeyNewAtom
  cliOneTimePreKeyFilesSaveAtom cliKyberPreKeyFilesSaveOneTimeAtom
  cliKyberPreKeyFilesSaveLastResortAtom
  cliPublicFilesOneTimePreKeyAtom cliPublicFilesKyberPreKeyAtom
  cliPublicFilesKyberPreKeySym
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  pathPoolPhys pathPoolSlots6400 dirPutStringPoolPhys dirPutStringPoolSlots6400
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
  KeygenPoolContracts
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  pubKyberPoolPhys pubKyberPoolSlots6400
  cliSpkEncodeToVecDeserSpec cliKyberPreKeyNewDeserSpec
  cliOneTimePreKeyFilesSaveDeserSpec cliKyberPreKeyFilesSaveOneTimeDeserSpec
  cliKyberPreKeyFilesSaveLastResortDeserSpec cliPublicFilesOneTimePreKeyDeserSpec
  cliPublicFilesKyberPreKeyDeserSpec CliKeygenAtomContracts
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  kemPublicKeyLengthSpec_frameX16 kemPublicKeyLengthSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64

private structure SavedSimd (pre post : MachineRegs) : Prop where
  d8_eq  : post.simd.v8.truncate 64  = pre.simd.v8.truncate 64  := by rfl
  d9_eq  : post.simd.v9.truncate 64  = pre.simd.v9.truncate 64  := by rfl
  d10_eq : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl
  d11_eq : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl
  d12_eq : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl
  d13_eq : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl
  d14_eq : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl
  d15_eq : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl

private structure SavedSimdStep (a b' : MachineRegs) : Prop where
  d8_eq  : b'.simd.v8.truncate 64  = a.simd.v8.truncate 64  := by try dsimp only; first | done | rfl | (apply SavedSimd.d8_eq; assumption)
  d9_eq  : b'.simd.v9.truncate 64  = a.simd.v9.truncate 64  := by try dsimp only; first | done | rfl | (apply SavedSimd.d9_eq; assumption)
  d10_eq : b'.simd.v10.truncate 64 = a.simd.v10.truncate 64 := by try dsimp only; first | done | rfl | (apply SavedSimd.d10_eq; assumption)
  d11_eq : b'.simd.v11.truncate 64 = a.simd.v11.truncate 64 := by try dsimp only; first | done | rfl | (apply SavedSimd.d11_eq; assumption)
  d12_eq : b'.simd.v12.truncate 64 = a.simd.v12.truncate 64 := by try dsimp only; first | done | rfl | (apply SavedSimd.d12_eq; assumption)
  d13_eq : b'.simd.v13.truncate 64 = a.simd.v13.truncate 64 := by try dsimp only; first | done | rfl | (apply SavedSimd.d13_eq; assumption)
  d14_eq : b'.simd.v14.truncate 64 = a.simd.v14.truncate 64 := by try dsimp only; first | done | rfl | (apply SavedSimd.d14_eq; assumption)
  d15_eq : b'.simd.v15.truncate 64 = a.simd.v15.truncate 64 := by try dsimp only; first | done | rfl | (apply SavedSimd.d15_eq; assumption)

private theorem savedSimd_of_cs {a b b' c : MachineRegs} (_hab : SavedSimd a b)
    (hbc : CalleeSavedPreserved b' c) (hs : SavedSimdStep a b' := by exact {}) : SavedSimd a c :=
  { d8_eq := hbc.d8_eq.trans hs.d8_eq, d9_eq := hbc.d9_eq.trans hs.d9_eq
    d10_eq := hbc.d10_eq.trans hs.d10_eq, d11_eq := hbc.d11_eq.trans hs.d11_eq
    d12_eq := hbc.d12_eq.trans hs.d12_eq, d13_eq := hbc.d13_eq.trans hs.d13_eq
    d14_eq := hbc.d14_eq.trans hs.d14_eq, d15_eq := hbc.d15_eq.trans hs.d15_eq }

private theorem pull_vec_exists {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {R Q : SepProp}
    (h : ∀ cap bufPtr,
      ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) dq bufPtr ∗
        ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp)) ∗ R) ⊢ Q) :
    (RustVecU8Own block ptr dq bs ∗ R) ⊢ Q := by
  dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨h24, hle, h63, hne, hbnd⟩ => ?_
  exact Entails.trans (by sep_perm) (h cap bufPtr h24 hle h63 hne hbnd)

private theorem open_spk_pub_sig {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {rec : SignedPreKeyRecordStructure} :
    SignedPreKeyRecordStructureOwn block ptr dq rec ⊢
      ∃ₛ pad4 : List (BitVec 8), ∃ₛ pkCap : Nat, ∃ₛ pkPtr : BitVec 64,
        ∃ₛ sigCap : Nat, ∃ₛ sigPtr : BitVec 64,
        ⌜ptr.toNat + 88 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧
          ptr.toNat + 24 ≤ 2 ^ 64 ∧ rec.publicKey.length ≤ pkCap ∧ pkCap < 2 ^ 63 ∧
          pkPtr ≠ 0#64 ∧ pkPtr.toNat + pkCap ≤ 2 ^ 64 ∧
          (ptr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ rec.signature.length ≤ sigCap ∧ sigCap < 2 ^ 63 ∧
          sigPtr ≠ 0#64 ∧ sigPtr.toNat + sigCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr dq (BitVec.ofNat 64 pkCap) ∗
        ptsToU64 (ptr + 8#64) dq pkPtr ∗
        ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 rec.publicKey.length) ∗
        (if pkCap = 0 then emp
         else ptsTo pkPtr dq rec.publicKey ∗
           (if dq = .full then
              ptsToUninit (pkPtr + BitVec.ofNat 64 rec.publicKey.length) (pkCap - rec.publicKey.length) ∗
              block pkPtr pkCap
            else emp)) ∗
        RustVecU8Own block (ptr + 24#64) dq rec.privateKey ∗
        ptsToU64 (ptr + 48#64) dq (BitVec.ofNat 64 sigCap) ∗
        ptsToU64 (ptr + 56#64) dq sigPtr ∗
        ptsToU64 (ptr + 64#64) dq (BitVec.ofNat 64 rec.signature.length) ∗
        (if sigCap = 0 then emp
         else ptsTo sigPtr dq rec.signature ∗
           (if dq = .full then
              ptsToUninit (sigPtr + BitVec.ofNat 64 rec.signature.length) (sigCap - rec.signature.length) ∗
              block sigPtr sigCap
            else emp)) ∗
        ptsToU64 (ptr + 72#64) dq rec.timestamp ∗
        ptsToU32 (ptr + 80#64) dq rec.id ∗
        ptsTo (ptr + 84#64) dq pad4 := by
  dsimp only [SignedPreKeyRecordStructureOwn]
  refine AtomSep.sepExists_elim fun pad4 => AtomSep.pure_sepConj_elim_left fun ⟨h88, hp4⟩ => ?_
  refine pull_vec_exists fun pkCap pkPtr hpk24 hpk_le hpk63 hpk_ne hpk_bnd => ?_
  refine Entails.trans (by sep_cancel; exact Entails.rfl)
    (pull_vec_exists (ptr := ptr + 48#64) (bs := rec.signature)
      fun sigCap sigPtr hsig24 hsig_le hsig63 hsig_ne hsig_bnd => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ pkCap)
  refine Entails.trans ?_ (sepExists_intro _ pkPtr)
  refine Entails.trans ?_ (sepExists_intro _ sigCap)
  refine Entails.trans ?_ (sepExists_intro _ sigPtr)
  refine pure_sepConj_intro_left
    ⟨h88, hp4, hpk24, hpk_le, hpk63, hpk_ne, hpk_bnd, hsig24, hsig_le, hsig63, hsig_ne, hsig_bnd⟩ ?_
  simp only [BitVec.add_assoc]
  sep_perm

private theorem reaches_open_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ RustVecU8Own block ptr dq bs ∗ R)
    (hk : ∀ cap bufPtr,
      ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ptr + 8#64) dq bufPtr ∗
          ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr dq bs ∗
             (if dq = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
              else emp)) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sym_open_inv [RustVecU8Own] as ⟨cap, bufPtr, h24, hle, h63, hne, hbnd⟩
  exact Reaches.mono_pre (by sep_perm) (hk cap bufPtr h24 hle h63 hne hbnd)

private theorem leBytes32_eq_le32 (v : BitVec 32) : leBytes32 v = le32 v := rfl

private theorem trunc32_zext64_32 (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem decimalBytes_eq_parse (n : Nat) :
    decimalBytes n = LibsignalBinary.Proofs.Cli.ParseDefs.decimalBytes n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    unfold decimalBytes
    by_cases h9 : m ≤ 9
    · rw [decimalBytes_le_nine h9]; simp [h9]
    · rw [decimalBytes_gt_nine (by omega)]; simp [h9, ih (m / 10) (by omega)]

private theorem poolAllocPhys_mono {a b : Nat} (h : a ≤ b) :
    poolAllocPhys a ≤ poolAllocPhys b := by
  unfold poolAllocPhys
  repeat (first | split | omega)

private theorem poolAllocSlots6400_mono {a b : Nat} (h : a ≤ b) :
    poolAllocSlots6400 a ≤ poolAllocSlots6400 b := by
  unfold poolAllocSlots6400
  repeat (first | split | omega)

private theorem pathPoolPhys_mono_name {dirLen a b : Nat} (h : a ≤ b) :
    pathPoolPhys dirLen a ≤ pathPoolPhys dirLen b := by
  unfold pathPoolPhys; dsimp only
  split
  · omega
  · split
    · omega
    · have hmono :
          poolAllocPhys (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + a)) ≤
          poolAllocPhys (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + b)) :=
        poolAllocPhys_mono (by simp only [Nat.max_def]; repeat (first | split | omega))
      omega

private theorem pathPoolSlots6400_mono_name {dirLen a b : Nat} (h : a ≤ b) :
    pathPoolSlots6400 dirLen a ≤ pathPoolSlots6400 dirLen b := by
  unfold pathPoolSlots6400; dsimp only
  split
  · omega
  · split
    · omega
    · have hmono :
          poolAllocSlots6400 (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + a)) ≤
          poolAllocSlots6400 (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + b)) :=
        poolAllocSlots6400_mono (by simp only [Nat.max_def]; repeat (first | split | omega))
      omega

private theorem sp208_bounds {sp : BitVec 64} (h208 : 208 ≤ sp.toNat) :
    ((sp - 208#64) + 16#64).toNat + 24 ≤ 2 ^ 64 ∧
    ((sp - 208#64) + 40#64).toNat + 4 ≤ 2 ^ 64 ∧
    ((sp - 208#64) + 40#64).toNat + 24 ≤ 2 ^ 64 ∧
    ((sp - 208#64) + 64#64).toNat + 48 ≤ 2 ^ 64 ∧
    ((sp - 208#64) + 64#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 208#64).toNat = sp.toNat - 208 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h208)]; rfl
  have h16 : ((sp - 208#64) + 16#64).toNat = sp.toNat - 208 + 16 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 208 + 16) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h40 : ((sp - 208#64) + 40#64).toNat = sp.toNat - 208 + 40 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 208 + 40) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h64 : ((sp - 208#64) + 64#64).toNat = sp.toNat - 208 + 64 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 208 + 64) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  omega

@[expose] def sliceConcat3NzDeserSpec (γ : GName) (pl : LinkPlacement)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 96 + 4880
  pre := fun rb =>
    let tot := s0.length + s1.length + s2.length
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      p2.toNat + s2.length ≤ 2 ^ 64 ∧
      s0.length ≠ 0 ∧ s1.length ≠ 0 ∧ s2.length ≠ 0 ∧
      tot ≤ 2 ^ 30 ∧
      poolAllocPhys tot ≤ remPhys ∧ poolAllocSlots6400 tot ≤ remSlots6400⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let tot := s0.length + s1.length + s2.length
    RustVecU8Own (MallocngBlock γ) sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys tot) (remSlots6400 - poolAllocSlots6400 tot)

#derive_abi_frames sliceConcat3NzDeserSpec

set_option maxHeartbeats 400000 in
theorem slice_concat3_nz_deser_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl)
    (hno_ven : ∀ off, pl.veneerAt cliSliceConcatAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat3NzDeserSpec γ pl sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hven_shim := hno_ven 0x5c
  have hven_alloc := hno_ven 0x68
  have hven_mc0 := hno_ven 0xa8
  have hven_mc1 := hno_ven 0xe0
  have hven_mc2 := hno_ven 0x11c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  have halloc := pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor
    (s0.length + s1.length + s2.length) remPhys remSlots6400
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hplR.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [sliceConcat3NzDeserSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl48, hp0_bnd, hp1_bnd, hp2_bnd, hz0, hz1, hz2, htot_1g, hphys, hslots⟩ => ?_
  subst hx0 hx1
  let tot := s0.length + s1.length + s2.length
  have htot0 : tot ≠ 0 := by dsimp [tot]; omega
  have htot63 : tot < 2 ^ 63 := by dsimp [tot]; omega
  have htot64 : tot < 2 ^ 64 := by dsimp [tot]; omega
  sym_stack_alloc 96; sym_steps; sym_branch hbr_ovf1
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf1; omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
        BitVec.ofNat 64 (s0.length + s1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]; sym_branch hbr_ovf2
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s2.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : s0.length + s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf2; omega
    · have hadd012 : BitVec.ofNat 64 s2.length + BitVec.ofNat 64 (s0.length + s1.length) =
          BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; dsimp [tot]; congr 1; omega
      rw [hadd012]; sym_branch hbr_tbz
      · sym_steps; have htot_ne : BitVec.ofNat 64 tot ≠ 0#64 := ofNat64_ne_zero htot0 htot64
        sym_branch hbr_z
        · exfalso; exact htot_ne (by simpa using hbr_z)
        · sym_call hshim; sym_steps
          have htot_toNat : (BitVec.ofNat 64 tot).toNat = tot := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
          have hpure_alloc :
              (BitVec.ofNat 64 tot).toNat = tot ∧
              1 ≤ tot ∧ tot ≤ 2 ^ 30 ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ tot ∧
              poolAllocPhys tot ≤ remPhys ∧ poolAllocSlots6400 tot ≤ remSlots6400 :=
            ⟨htot_toNat, by omega, htot_1g, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
          sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
          obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
          rw [hbuf] at hnew_ne hnew_bnd ⊢
          sym_steps; sym_branch hbr_oom
          · exfalso; exact hnew_ne (by simpa using hbr_oom)
          · sym_steps; sym_branch hbr_hi0
            · exfalso
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                Nat.mod_eq_of_lt (by omega : s0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
            · sym_steps
              have hs0_nat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs1_nat : (BitVec.ofNat 64 s1.length).toNat = s1.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hs2_nat : (BitVec.ofNat 64 s2.length).toNat = s2.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have huninit_split : ptsToUninit buf tot =
                  (ptsToUninit buf s0.length ∗
                    (ptsToUninit (buf + BitVec.ofNat 64 s0.length) s1.length ∗
                      ptsToUninit (buf + BitVec.ofNat 64 s0.length + BitVec.ofNat 64 s1.length) s2.length)) := by
                rw [show tot = s0.length + (s1.length + s2.length) by dsimp [tot]; omega,
                  ptsToUninit_add (addr := buf) (m := s0.length) (n := s1.length + s2.length) (by omega),
                  ptsToUninit_add (addr := buf + BitVec.ofNat 64 s0.length) (m := s1.length) (n := s2.length) (by omega)]
              rw [show ptsToUninit buf (s0.length + s1.length + s2.length) = ptsToUninit buf tot from rfl,
                huninit_split]
              have hne0 : BitVec.ofNat 64 s0.length ≠ 0#64 := ofNat64_ne_zero hz0 (by omega)
              sym_branch hbr_z0
              · exfalso; exact hne0 (by simpa using hbr_z0)
              · sym_steps
                have hmc0_pure : s0.length = (BitVec.ofNat 64 s0.length).toNat ∧
                    buf.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 ∧
                    p0.toNat + (BitVec.ofNat 64 s0.length).toNat ≤ 2 ^ 64 :=
                  ⟨hs0_nat.symm, by rw [hs0_nat]; omega, by rw [hs0_nat]; exact hp0_bnd⟩
                rw [show ptsToUninit buf s0.length =
                  ptsToUninit buf (BitVec.ofNat 64 s0.length).toNat by rw [hs0_nat]]
                have hmc0 := hmemcpy dq0 s0
                sym_call hmc0; sym_steps
                have hsub1 : BitVec.ofNat 64 tot - BitVec.ofNat 64 s0.length =
                    BitVec.ofNat 64 (s1.length + s2.length) := by
                  rw [ofNat64_sub (by omega) htot64]; congr 1; dsimp [tot]; omega
                rw [hsub1]; sym_branch hbr_hi1
                · exfalso
                  simp only [BitVec.lt_def, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : s1.length + s2.length < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : s1.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi1; omega
                · have hne1 : BitVec.ofNat 64 s1.length ≠ 0#64 := ofNat64_ne_zero hz1 (by omega)
                  sym_branch hbr_z1
                  · exfalso; exact hne1 (by simpa using hbr_z1)
                  · sym_steps
                    have hdst1_bnd : (buf + BitVec.ofNat 64 s0.length).toNat + s1.length ≤ 2 ^ 64 := by
                      rw [BitVec.toNat_add, hs0_nat, Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
                    have hmc1_pure : s1.length = (BitVec.ofNat 64 s1.length).toNat ∧
                        (buf + BitVec.ofNat 64 s0.length).toNat +
                          (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 ∧
                        p1.toNat + (BitVec.ofNat 64 s1.length).toNat ≤ 2 ^ 64 :=
                      ⟨hs1_nat.symm, by rw [hs1_nat]; exact hdst1_bnd, by rw [hs1_nat]; exact hp1_bnd⟩
                    rw [show ptsToUninit (buf + BitVec.ofNat 64 s0.length) s1.length =
                      ptsToUninit (buf + BitVec.ofNat 64 s0.length) (BitVec.ofNat 64 s1.length).toNat
                      by rw [hs1_nat]]
                    have hmc1 := hmemcpy dq1 s1
                    sym_call hmc1; sym_steps
                    rw [ofNat64_add (by omega : s0.length + s1.length < 2 ^ 64)]
                    have hsub2 : BitVec.ofNat 64 tot - BitVec.ofNat 64 (s0.length + s1.length) =
                        BitVec.ofNat 64 s2.length := by
                      rw [ofNat64_sub (by omega) htot64]; congr 1; dsimp [tot]; omega
                    rw [hsub2]; sym_branch hbr_hi2
                    · exfalso; simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi2; omega
                    · have hne2 : BitVec.ofNat 64 s2.length ≠ 0#64 := ofNat64_ne_zero hz2 (by omega)
                      sym_branch hbr_z2
                      · exfalso; exact hne2 (by simpa using hbr_z2)
                      · sym_steps
                        have ha_assoc : ∀ p : BitVec 64,
                            p + BitVec.ofNat 64 s0.length + BitVec.ofNat 64 s1.length =
                              p + BitVec.ofNat 64 (s0.length + s1.length) := by
                          intro p; rw [BitVec.add_assoc, ofNat64_add (by omega)]
                        rw [ha_assoc]
                        have hs01_nat : (BitVec.ofNat 64 (s0.length + s1.length)).toNat =
                            s0.length + s1.length := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        have hdst2_bnd : (buf + BitVec.ofNat 64 (s0.length + s1.length)).toNat +
                            s2.length ≤ 2 ^ 64 := by
                          rw [BitVec.toNat_add, hs01_nat, Nat.mod_eq_of_lt (b := 2 ^ 64)] <;> omega
                        have hmc2_pure : s2.length = (BitVec.ofNat 64 s2.length).toNat ∧
                            (buf + BitVec.ofNat 64 (s0.length + s1.length)).toNat +
                              (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 ∧
                            p2.toNat + (BitVec.ofNat 64 s2.length).toNat ≤ 2 ^ 64 :=
                          ⟨hs2_nat.symm, by rw [hs2_nat]; exact hdst2_bnd, by rw [hs2_nat]; exact hp2_bnd⟩
                        rw [show ptsToUninit (buf + BitVec.ofNat 64 (s0.length + s1.length)) s2.length =
                          ptsToUninit (buf + BitVec.ofNat 64 (s0.length + s1.length))
                            (BitVec.ofNat 64 s2.length).toNat by rw [hs2_nat]]
                        have hmc2 := hmemcpy dq2 s2
                        sym_call hmc2; sym_steps
                        have htot_s012 : BitVec.ofNat 64 (s0.length + s1.length) +
                            BitVec.ofNat 64 s2.length = BitVec.ofNat 64 tot := by rw [ofNat64_add htot64]
                        rw [htot_s012]; sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                        have hmerge01 := ptsTo_opt_merge (a := s0) (b := s1) (buf := buf) (by omega)
                        have hmerge012 : (ptsTo buf .full (s0 ++ s1) ∗
                            ptsTo (buf + BitVec.ofNat 64 (s0.length + s1.length)) .full s2) ⊢
                            ptsTo buf .full (s0 ++ s1 ++ s2) := by
                          have hl : (s0 ++ s1).length = s0.length + s1.length := List.length_append
                          rw [← hl]
                          exact ptsTo_opt_merge (a := s0 ++ s1) (b := s2) (buf := buf) (by rw [hl]; omega)
                        have hlen012 : (s0 ++ s1 ++ s2).length = tot := by
                          simp only [List.length_append]; rfl
                        have hpack := Entails.trans
                          (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                            (bufPtr := buf) (bs := s0 ++ s1 ++ s2) hsret24
                            (by rw [hlen012]; exact htot63) hnew_ne (by rw [hlen012]; exact hnew_bnd))
                          cliExactByteVecOwn_to_vec
                        simp only [hlen012, show ¬ tot = 0 from htot0, ↓reduceIte] at hpack
                        refine Entails.trans ?_ (bupd_intro _)
                        sep_rw [hmerge01]; sep_rw [hmerge012]; sep_rw [hpack]; sep_cancel
      · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

private theorem slice_concat3_nz_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat3NzDeserSpec γ pl sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  slice_concat3_nz_deser_gen_ok hplR (hplK.no_veneers cliSliceConcatAtom.id)
    (Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    hrt pool sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

set_option maxHeartbeats 600000 in
private theorem cli_pub_kyber_tail_1b8_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplK : CliKeygenPlacement pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (rb : MachineRegs) (pathPtr : BitVec 64) (pathLen : Nat) (dqSub : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes fileVal : List (BitVec 8)) (recId : BitVec 32)
    (sretPad40 : List (BitVec 8)) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hsret48 : rb.x0.toNat + 48 ≤ 2 ^ 64) (hsretPad40 : sretPad40.length = 40)
    (hsub_bnd : rb.x2.toNat + subdirBytes.length ≤ 2 ^ 64)
    (hsub64 : subdirBytes.length ≤ 64) (hch256 : changed.length ≤ 256)
    (hphys :
      poolAllocPhys 1568 + poolAllocPhys 1569 + poolAllocPhys 64 + poolAllocPhys 1637 +
        DECIMAL_POOL_PHYS + pathPoolPhys subdirBytes.length 10 +
        dirPutStringPoolPhys changed.length + 4096 ≤ remPhys)
    (hslots :
      poolAllocSlots6400 1568 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
        poolAllocSlots6400 1637 + DECIMAL_POOL_SLOTS6400 +
        pathPoolSlots6400 subdirBytes.length 10 +
        dirPutStringPoolSlots6400 changed.length + 4096 ≤ remSlots6400)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 208 ≤ rb.sp.toNat)
    (rb1 : MachineRegs)
    (hsp1 : rb1.sp = rb.sp - 208#64) (hx19_1 : rb1.x19 = rb.x0) (hx22_1 : rb1.x22 = rb.x2)
    (hx24_1 : rb1.x24 = BitVec.zeroExtend 64 recId)
    (hx29_1 : rb1.x29 = (rb.sp - 208#64) + 112#64) (hsimd1 : SavedSimd rb rb1) :
    let rp4 := remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 - poolAllocPhys 1637
    let rs4 := remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
      poolAllocSlots6400 64 - poolAllocSlots6400 1637
    Reaches onExit (pl.atomAddr cliPublicFilesKyberPreKeyAtom.id + 0x1b8#64)
      (ctx ∗ regsOwn rb1 ∗
        StackBelow (rb.sp - 208#64) (1400 + 4960 - 208) ∗
        ptsTo (rb.sp - 208#64) .full (leBytes64 (BitVec.ofNat 64 subdirBytes.length) ++ leBytes64 rb.x1) ∗
        RustVecU8Own (MallocngBlock γ) ((rb.sp - 208#64) + 16#64) .full fileVal ∗
        ptsToUninit ((rb.sp - 208#64) + 40#64) 24 ∗
        ptsToUninit ((rb.sp - 208#64) + 64#64) 24 ∗
        ptsToUninit ((rb.sp - 208#64) + 88#64) 24 ∗
        ptsTo ((rb.sp - 208#64) + 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 208#64) + 128#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo ((rb.sp - 208#64) + 144#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo ((rb.sp - 208#64) + 160#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 208#64) + 176#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 208#64) + 192#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit rb.x0 8 ∗ ptsTo (rb.x0 + 8#64) .full sretPad40 ∗
        DirOwn (MallocngBlock γ) rb.x1 pathPtr pathLen .full changed ∗
        ptsTo rb.x2 dqSub subdirBytes ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (1400 + 4960) ∗
        (ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) rb.x0 .full (some ()) ∗
          DirOwn (MallocngBlock γ) rb.x1 pathPtr pathLen .full
            (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert changed
              (pathBytes subdirBytes (decimalBytes recId.toNat)) fileVal) ∗
          ptsTo rb.x2 dqSub subdirBytes ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
            (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length))) := by
  intro rp4 rs4
  have hcode : ctx ⊢ CodeAtomLoaded cliPublicFilesKyberPreKeyAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have v1c0 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x1c0
  have v1d8 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x1d8
  have v1e8 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x1e8
  have v1fc := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x1fc
  let decBs := decimalBytes recId.toNat
  have hdec_pos : 1 ≤ decBs.length := by
    dsimp [decBs]; rw [decimalBytes_eq_parse]; exact decimalBytes_length_pos recId.toNat
  have hdec_le10 : decBs.length ≤ 10 := by
    dsimp [decBs]; rw [decimalBytes_eq_parse]; exact decimalBytes_u32_length_le_ten recId.isLt
  have hpp_mono := pathPoolPhys_mono_name (dirLen := subdirBytes.length) hdec_le10
  have hps_mono := pathPoolSlots6400_mono_name (dirLen := subdirBytes.length) hdec_le10
  obtain ⟨_, _, hs40_24, _, hs64_24⟩ := sp208_bounds hsp_bound
  have hr1 : rb1 = { rb1 with
      sp := rb.sp - 208#64, x19 := rb.x0, x22 := rb.x2,
      x24 := BitVec.zeroExtend 64 recId, x29 := (rb.sp - 208#64) + 112#64 } := by
    cases rb1; subst hsp1 hx19_1 hx22_1 hx24_1 hx29_1; rfl
  rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]
  have hsp64_eq : rb.sp - 208#64 + 112#64 - 48#64 = rb.sp - 208#64 + 64#64 := by bv_omega
  sym_steps
  rw [hsp64_eq]
  -- +0x1c0: bl cliDecimalAtom(sp'+64, w24)
  have hdec_call := pool.decimal_ok ((rb.sp - 208#64) + 64#64) recId
    gid0 ma0 m0 paFloor saFloor rp4 rs4
  have hpure_dec :
      (rb.sp - 208#64) + 64#64 = (rb.sp - 208#64) + 64#64 ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 recId) = recId ∧
      ((rb.sp - 208#64) + 64#64).toNat + 24 ≤ 2 ^ 64 ∧
      DECIMAL_POOL_PHYS ≤ rp4 ∧ DECIMAL_POOL_SLOTS6400 ≤ rs4 :=
    ⟨rfl, trunc32_zext64_32 recId, hs64_24, by omega, by omega⟩
  sym_call hdec_call
  have hsimd2 := savedSimd_of_cs hsimd1 ‹CalleeSavedPreserved _ _›
  refine reaches_open_vec (block := MallocngBlock γ) (ptr := (rb.sp - 208#64) + 64#64)
    (dq := .full) (bs := decBs) (by sep_cancel; exact Entails.rfl)
    fun decCap decPtr _ hdec_le_dcap hdcap63 hdp_ne hdp_bnd => ?_
  have hdcap_ne : decCap ≠ 0 := by omega
  simp only [hdcap_ne, ↓reduceIte, BitVec.add_assoc,
    show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl,
    show (64#64 : BitVec 64) + 16#64 = 80#64 from rfl]
  have hp_dec72 := ptsToU64_pair_eq ((rb.sp - 208#64) + 72#64) decPtr (BitVec.ofNat 64 decBs.length)
  simp only [BitVec.add_assoc, show (72#64 : BitVec 64) + 8#64 = 80#64 from rfl] at hp_dec72
  sep_rw [Entails.of_eq hp_dec72]
  rw [← ptsToU64_pair_eq (rb.sp - 208#64) (BitVec.ofNat 64 subdirBytes.length) rb.x1]
  sym_steps
  -- +0x1d8: bl cliPathAtom(sp'+40, subdirPtr, subdirLen, decPtr, decLen)
  let rp5 := rp4 - DECIMAL_POOL_PHYS
  let rs5 := rs4 - DECIMAL_POOL_SLOTS6400
  have hpath_call := pool.path_ok ((rb.sp - 208#64) + 40#64) rb.x2 decPtr dqSub .full
    subdirBytes decBs gid0 ma0 m0 paFloor saFloor rp5 rs5
  have hpure_path :
      (rb.sp - 208#64) + 40#64 = (rb.sp - 208#64) + 40#64 ∧
      rb.x2 = rb.x2 ∧
      BitVec.ofNat 64 subdirBytes.length = BitVec.ofNat 64 subdirBytes.length ∧
      decPtr = decPtr ∧
      BitVec.ofNat 64 decBs.length = BitVec.ofNat 64 decBs.length ∧
      ((rb.sp - 208#64) + 40#64).toNat + 24 ≤ 2 ^ 64 ∧
      rb.x2.toNat + subdirBytes.length ≤ 2 ^ 64 ∧
      decPtr.toNat + decBs.length ≤ 2 ^ 64 ∧
      subdirBytes.length + 1 + decBs.length ≤ 8192 ∧
      pathPoolPhys subdirBytes.length decBs.length ≤ rp5 ∧
      pathPoolSlots6400 subdirBytes.length decBs.length ≤ rs5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, hs40_24, hsub_bnd, by omega, by omega, by omega, by omega⟩
  sym_call hpath_call
  have hsimd3 := savedSimd_of_cs hsimd2 ‹CalleeSavedPreserved _ _›
  sym_steps
  -- +0x1e8: bl cliDirPutStringAtom(pubDirPtr, sp'+40, sp'+16)
  let rp6 := rp5 - pathPoolPhys subdirBytes.length decBs.length
  let rs6 := rs5 - pathPoolSlots6400 subdirBytes.length decBs.length
  have hput_call := pool.dir_put_string_ok rb.x1 pathPtr
    ((rb.sp - 208#64) + 40#64) ((rb.sp - 208#64) + 16#64) pathLen
    changed (pathBytes subdirBytes decBs) fileVal
    gid0 ma0 m0 paFloor saFloor rp6 rs6
  have hgrow_1g : 48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 := by
    unfold rawVecGrowOneCap; simp only [Nat.max_def]; repeat (first | split | omega)
  have hpure_put :
      rb.x1 = rb.x1 ∧
      (rb.sp - 208#64) + 40#64 = (rb.sp - 208#64) + 40#64 ∧
      (rb.sp - 208#64) + 16#64 = (rb.sp - 208#64) + 16#64 ∧
      48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
      dirPutStringPoolPhys changed.length ≤ rp6 ∧
      dirPutStringPoolSlots6400 changed.length ≤ rs6 :=
    ⟨rfl, rfl, rfl, hgrow_1g, by omega, by omega⟩
  sym_call hput_call
  have hsimd4 := savedSimd_of_cs hsimd3 ‹CalleeSavedPreserved _ _›
  sym_steps
  have hdcap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := ofNat64_ne_zero hdcap_ne (by omega)
  sym_branch hcbz_dcap
  · exfalso; simp [hdcap_bv_ne] at hcbz_dcap
  · -- +0x1fc: bl __rust_dealloc(decPtr, decCap, 1)
    let rp7 := rp6 - dirPutStringPoolPhys changed.length
    let rs7 := rs6 - dirPutStringPoolSlots6400 changed.length
    refine reaches_forget_vec_data decPtr decCap decBs hdec_le_dcap
      (by omega) (by sep_cancel; exact Entails.rfl) ?_
    sym_steps
    have hdealloc4 := pool.rust_dealloc_ok decPtr decCap gid0 ma0 m0 paFloor saFloor rp7 rs7
    have hpure_d4 : decPtr = decPtr ∧ decPtr ≠ 0#64 := ⟨rfl, hdp_ne⟩
    sym_call hdealloc4
    have hsimd5 := savedSimd_of_cs hsimd4 ‹CalleeSavedPreserved _ _›
    sym_steps
    -- Reclaim remaining stack slots and free frame
    rw [← ptsToU64_pair_eq ((rb.sp - 208#64) + 72#64) decPtr (BitVec.ofNat 64 decBs.length)]
    simp only [BitVec.add_assoc, show (72#64 : BitVec 64) + 8#64 = 80#64 from rfl]
    refine reaches_forget_pair16 (rb.sp - 208#64) _ _ (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_forget_vecHdr24 ((rb.sp - 208#64) + 64#64) _ _ _
      (by simp only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl,
            show (64#64 : BitVec 64) + 16#64 = 80#64 from rfl]; sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb.sp - 208#64) + 64#64) 24 24 (by decide)
      (by simp only [BitVec.add_assoc, show (64#64 : BitVec 64) + 24#64 = 88#64 from rfl]; sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 208#64); sym_stack_free
    rcases hsimd5 with ⟨_, _, _, _, _, _, _, _⟩
    sym_ret
    have hheap_final :
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp7 rs7 ⊢
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
            (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length) :=
      deserHeap0_mono γ pl
        (by dsimp only [rp7, rp6, rp5, rp4, pubKyberPoolPhys]; omega)
        (by dsimp only [rs7, rs6, rs5, rs4, pubKyberPoolSlots6400]; omega)
    have hres_pack :
        (ptsTo rb.x0 .full (leBytes64 0xfffffffffffffffe#64) ∗
          ptsTo (rb.x0 + 8#64) .full sretPad40) ⊢
        ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) rb.x0 .full (some ()) := by
      dsimp only [ResultNeg2AnyErrOwn, ptsToU64, resultOkNeg2Word]
      refine Entails.trans ?_ (sepExists_intro _ sretPad40)
      exact pure_sepConj_intro_left ⟨hsret48, by decide, hsretPad40⟩ (by sep_cancel)
    refine Entails.trans ?_ (bupd_intro _)
    sep_rw [hheap_final]; sep_rw [hres_pack]; sep_cancel

set_option maxHeartbeats 600000 in
private theorem cli_pub_kyber_pre_key_deser_atom_impl
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec)
    (sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPublicFilesKyberPreKeyAtom.id) ctx
      (cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
        pathLen dqSub dqRec changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliPublicFilesKyberPreKeyAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have v4c := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x4c
  have v6c := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x6c
  have v78 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x78
  have v8c := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x8c
  have ve8 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0xe8
  have vf8 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0xf8
  have v11c := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x11c
  have v12c := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x12c
  have v138 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x138
  have v14c := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x14c
  have v17c := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x17c
  have v190 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x190
  have v1a0 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x1a0
  have v1b4 := hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id 0x1b4
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hplR.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cliPublicFilesKyberPreKeyDeserSpec]
  refine reaches_pull_pure_4 fun
      ⟨hx0, hx1, hx2, hx3, hx4, hsret48, hsub_bnd, hsub64, hch256,
        ⟨ekRaw, hpk_eq, hek_len⟩, hsig_len, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2 hx4
  have hpk_len : rec.publicKey.length = 1569 := by rw [hpk_eq]; simp [hek_len]
  have hphys_sum :
      poolAllocPhys 1568 + poolAllocPhys 1569 + poolAllocPhys 64 + poolAllocPhys 1637 +
        DECIMAL_POOL_PHYS + pathPoolPhys subdirBytes.length 10 +
        dirPutStringPoolPhys changed.length + 4096 ≤ remPhys := hphys
  have hslots_sum :
      poolAllocSlots6400 1568 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
        poolAllocSlots6400 1637 + DECIMAL_POOL_SLOTS6400 +
        pathPoolSlots6400 subdirBytes.length 10 +
        dirPutStringPoolSlots6400 changed.length + 4096 ≤ remSlots6400 := hslots
  sep_rw [open_spk_pub_sig (block := MallocngBlock γ) (ptr := rb.x4) (dq := dqRec) (rec := rec)]
  sym_open_inv as ⟨pad4, pkCap, pkPtr, sigCap, sigPtr,
    hrec88, hpad4_len, hpk24, hpk_le_cap, hpkcap63, hpk_ne, hpk_bnd,
    hsig24, hsig_le_cap, hsigcap63, hsig_ne, hsig_bnd⟩
  have hpkcap_ne : pkCap ≠ 0 := by omega
  have hsigcap_ne : sigCap ≠ 0 := by omega
  simp only [hpkcap_ne, hsigcap_ne, ↓reduceIte, hsig_len]
  rw [hpk_eq, show (8#8 :: ekRaw).length = 1569 by simp [hek_len]]
  have hpk_cons : ptsTo pkPtr dqRec (8#8 :: ekRaw) =
      (ptsTo pkPtr dqRec [8#8] ∗ ptsTo (pkPtr + 1#64) dqRec ekRaw) := by
    change ptsTo pkPtr dqRec ([8#8] ++ ekRaw) = _
    rw [ptsTo_append (by simp [hek_len])]; rfl
  rw [hpk_cons]
  rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide)]
  refine reaches_mat_uninit (rb.x0 + 8#64) 40 (by sep_cancel; exact Entails.rfl)
    fun sretPad40 hsretPad40 => ?_
  sym_stack_alloc 208
  obtain ⟨hs16_24, hs40_4, _, hs64_48, _⟩ := sp208_bounds hsp_bound
  stack_frame split (rb.sp - 208#64) [16, 24, 24, 48, 16, 16, 16, 16, 16, 16]
  sym_steps
  -- +0x4c: bl kemPublicKeyLengthSym -> x0 = 1568#64
  sym_call hklen
  have hsimd1 := savedSimd_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hkret⟩
  rw [hkret]
  sym_steps
  -- +0x6c: bl __rust_no_alloc_shim
  sym_call hshim
  have hsimd2 := savedSimd_of_cs hsimd1 ‹CalleeSavedPreserved _ _›
  sym_steps
  -- +0x78: bl __rust_alloc(1568, 1) -> ptr26
  have halloc1 := pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots6400
  have hpure_a1 :
      (1568#64 : BitVec 64).toNat = 1568 ∧ 1 ≤ 1568 ∧ 1568 ≤ 2 ^ 30 ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 1568 ∧
      poolAllocPhys 1568 ≤ remPhys ∧ poolAllocSlots6400 1568 ≤ remSlots6400 :=
    ⟨rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
  sym_call halloc1
  have hsimd3 := savedSimd_of_cs hsimd2 ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hp26_ne, _, _, hp26_bnd⟩
  obtain ⟨ptr26, hp26_eq⟩ := exists_eq_of_ne hp26_ne
  rw [hp26_eq] at hp26_ne hp26_bnd ⊢
  sym_branch hoom1
  · exfalso; simp [hp26_ne] at hoom1
  · sym_steps
    -- +0x8c: bl memcpy(ptr26, pkPtr + 1, 1568)
    have hmc1 := hmemcpy dqRec ekRaw
    have hmc1_pure :
        ekRaw.length = (1568#64 : BitVec 64).toNat ∧
        ptr26.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        (pkPtr + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
      refine ⟨hek_len, by change ptr26.toNat + 1568 ≤ 2 ^ 64; omega, ?_⟩
      change (pkPtr + 1#64).toNat + 1568 ≤ 2 ^ 64; bv_omega
    rw [show ptsToUninit ptr26 1568 = ptsToUninit ptr26 (1568#64 : BitVec 64).toNat from rfl]
    sym_call hmc1
    have hsimd4 := savedSimd_of_cs hsimd3 ‹CalleeSavedPreserved _ _›
    sym_steps
    -- +0xe8: bl __rust_no_alloc_shim
    sym_call hshim
    have hsimd5 := savedSimd_of_cs hsimd4 ‹CalleeSavedPreserved _ _›
    sym_steps
    -- +0xf8: bl __rust_alloc(1569, 1) -> ptr27
    let rp1 := remPhys - poolAllocPhys 1568
    let rs1 := remSlots6400 - poolAllocSlots6400 1568
    have halloc2 := pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1569 rp1 rs1
    have hpure_a2 :
        (1569#64 : BitVec 64).toNat = 1569 ∧ 1 ≤ 1569 ∧ 1569 ≤ 2 ^ 30 ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 1569 ∧
        poolAllocPhys 1569 ≤ rp1 ∧ poolAllocSlots6400 1569 ≤ rs1 :=
      ⟨rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
    sym_call halloc2
    have hsimd6 := savedSimd_of_cs hsimd5 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hp27_ne, _, _, hp27_bnd⟩
    obtain ⟨ptr27, hp27_eq⟩ := exists_eq_of_ne hp27_ne
    rw [hp27_eq] at hp27_ne hp27_bnd ⊢
    sym_branch hoom2
    · exfalso; simp [hp27_ne] at hoom2
    · rw [ptsToUninit_add (addr := ptr27) (m := 1) (n := 1568) (by decide)]
      sym_steps
      rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 from rfl]
      -- +0x11c: bl memcpy(ptr27 + 1, ptr26, 1568)
      have hmc2 := hmemcpy .full ekRaw
      have hmc2_pure :
          ekRaw.length = (1568#64 : BitVec 64).toNat ∧
          (ptr27 + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          ptr26.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
        refine ⟨hek_len, ?_, by change ptr26.toNat + 1568 ≤ 2 ^ 64; omega⟩
        change (ptr27 + 1#64).toNat + 1568 ≤ 2 ^ 64; bv_omega
      rw [show ptsToUninit (ptr27 + 1#64) 1568 =
          ptsToUninit (ptr27 + 1#64) (1568#64 : BitVec 64).toNat from rfl]
      sym_call hmc2
      have hsimd7 := savedSimd_of_cs hsimd6 ‹CalleeSavedPreserved _ _›
      have hptr27_join :
          (ptsTo ptr27 .full [8#8] ∗ ptsTo (ptr27 + 1#64) .full ekRaw) =
            ptsTo ptr27 .full (8#8 :: ekRaw) := by
        change _ = ptsTo ptr27 .full ([8#8] ++ ekRaw)
        rw [ptsTo_append (by simp [hek_len])]; rfl
      sep_rw [Entails.of_eq hptr27_join]
      sym_steps
      -- +0x12c: bl __rust_no_alloc_shim
      sym_call hshim
      have hsimd8 := savedSimd_of_cs hsimd7 ‹CalleeSavedPreserved _ _›
      sym_steps
      -- +0x138: bl __rust_alloc(64, 1) -> ptr20
      let rp2 := rp1 - poolAllocPhys 1569
      let rs2 := rs1 - poolAllocSlots6400 1569
      have halloc3 := pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 64 rp2 rs2
      have hpure_a3 :
          (64#64 : BitVec 64).toNat = 64 ∧ 1 ≤ 64 ∧ 64 ≤ 2 ^ 30 ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 64 ∧
          poolAllocPhys 64 ≤ rp2 ∧ poolAllocSlots6400 64 ≤ rs2 :=
        ⟨rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
      sym_call halloc3
      have hsimd9 := savedSimd_of_cs hsimd8 ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨hp20_ne, _, _, hp20_bnd⟩
      obtain ⟨ptr20, hp20_eq⟩ := exists_eq_of_ne hp20_ne
      rw [hp20_eq] at hp20_ne hp20_bnd ⊢
      sym_branch hoom3
      · exfalso; simp [hp20_ne] at hoom3
      · sym_steps
        -- +0x14c: bl memcpy(ptr20, sigPtr, 64)
        have hmc3 := hmemcpy dqRec rec.signature
        have hmc3_pure :
            rec.signature.length = (64#64 : BitVec 64).toNat ∧
            ptr20.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
            sigPtr.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
          ⟨hsig_len, by change ptr20.toNat + 64 ≤ 2 ^ 64; omega,
            by change sigPtr.toNat + 64 ≤ 2 ^ 64; omega⟩
        rw [show ptsToUninit ptr20 64 = ptsToUninit ptr20 (64#64 : BitVec 64).toNat from rfl]
        sym_call hmc3
        have hsimd10 := savedSimd_of_cs hsimd9 ‹CalleeSavedPreserved _ _›
        -- Split stack slots for id4 (4 B @ sp'+40) and 3-slice array (48 B @ sp'+64)
        rw [ptsToUninit_add (addr := (rb.sp - 208#64) + 40#64) (m := 4) (n := 20) (by decide),
            ptsToUninit_add (addr := (rb.sp - 208#64) + 64#64) (m := 16) (n := 32) (by decide),
            ptsToUninit_add (addr := ((rb.sp - 208#64) + 64#64) + 16#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc]
        sym_steps
        have hsp64_eq : rb.sp - 208#64 + 112#64 - 48#64 = rb.sp - 208#64 + 64#64 := by bv_omega
        rw [hsp64_eq, leBytes32_eq_le32 rec.id,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 from rfl,
            show (64#64 : BitVec 64) + 16#64 = 80#64 from rfl,
            show (64#64 : BitVec 64) + (16#64 + 16#64) = 96#64 from rfl]
        -- Unpack the 3 stp pairs at sp'+64, sp'+80, sp'+96 into 6 ptsToU64 for slice_concat3
        rw [← ptsToU64_pair_eq ((rb.sp - 208#64) + 64#64) ((rb.sp - 208#64) + 40#64) 4#64,
            ← ptsToU64_pair_eq ((rb.sp - 208#64) + 80#64) ptr27 1569#64,
            ← ptsToU64_pair_eq ((rb.sp - 208#64) + 96#64) ptr20 64#64]
        simp only [BitVec.add_assoc]
        have hle32_len : (le32 rec.id).length = 4 := rfl
        have hpk_cons_len : (8#8 :: ekRaw).length = 1569 := by simp [hek_len]
        have htot_1637 : (le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length = 1637 := by
          omega
        rw [show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl,
            show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl,
            show (96#64 : BitVec 64) + 8#64 = 104#64 from rfl]
        sep_rw [Entails.of_eq (show ptsToU64 (rb.sp - 208#64 + 88#64) .full 1569#64 =
          ptsToU64 (rb.sp - 208#64 + 88#64) .full (BitVec.ofNat 64 (8#8 :: ekRaw).length) by
          rw [hpk_cons_len])]
        sep_rw [Entails.of_eq (show ptsToU64 (rb.sp - 208#64 + 104#64) .full 64#64 =
          ptsToU64 (rb.sp - 208#64 + 104#64) .full (BitVec.ofNat 64 rec.signature.length) by
          rw [hsig_len])]
        -- +0x17c: bl cliSliceConcatAtom (3 slices: le32 rec.id, 8#8 :: ekRaw, rec.signature)
        let rp3 := rp2 - poolAllocPhys 64
        let rs3 := rs2 - poolAllocSlots6400 64
        have hcat := slice_concat3_nz_deser_ok hplR hplK hctxS hrt pool
          ((rb.sp - 208#64) + 16#64) ((rb.sp - 208#64) + 64#64)
          ((rb.sp - 208#64) + 40#64) ptr27 ptr20 .full .full .full .full
          (le32 rec.id) (8#8 :: ekRaw) rec.signature
          gid0 ma0 m0 paFloor saFloor rp3 rs3
        have hcat_pp : poolAllocPhys ((le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length) ≤ rp3 := by
          rw [show (le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length = 1637 by omega]; omega
        have hcat_ps : poolAllocSlots6400 ((le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length) ≤ rs3 := by
          rw [show (le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length = 1637 by omega]; omega
        have hpure_cat :
            (rb.sp - 208#64) + 16#64 = (rb.sp - 208#64) + 16#64 ∧
            (rb.sp - 208#64) + 64#64 = (rb.sp - 208#64) + 64#64 ∧
            (3#64 : BitVec 64) = 3#64 ∧
            ((rb.sp - 208#64) + 16#64).toNat + 24 ≤ 2 ^ 64 ∧
            ((rb.sp - 208#64) + 64#64).toNat + 48 ≤ 2 ^ 64 ∧
            ((rb.sp - 208#64) + 40#64).toNat + (le32 rec.id).length ≤ 2 ^ 64 ∧
            ptr27.toNat + (ekRaw.length + 1) ≤ 2 ^ 64 ∧
            ptr20.toNat + rec.signature.length ≤ 2 ^ 64 ∧
            (le32 rec.id).length ≠ 0 ∧ (ekRaw.length + 1) ≠ 0 ∧ rec.signature.length ≠ 0 ∧
            (le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length ≤ 2 ^ 30 ∧
            poolAllocPhys ((le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length) ≤ rp3 ∧
            poolAllocSlots6400 ((le32 rec.id).length + (ekRaw.length + 1) + rec.signature.length) ≤ rs3 :=
          ⟨rfl, rfl, rfl, hs16_24, hs64_48, by rw [hle32_len]; exact hs40_4,
            by omega, by rw [hsig_len]; omega,
            by omega, by omega, by omega, by omega, hcat_pp, hcat_ps⟩
        sym_call hcat
        have hsimd11 := savedSimd_of_cs hsimd10 ‹CalleeSavedPreserved _ _›
        rw [htot_1637]
        -- +0x190: bl __rust_dealloc(ptr20, 64, 1)
        let rp4 := rp3 - poolAllocPhys 1637
        let rs4 := rs3 - poolAllocSlots6400 1637
        refine reaches_forget_ptsTo ptr20 64 (by sep_cancel; exact Entails.rfl) hsig_len ?_
        sym_steps
        have hdealloc1 := pool.rust_dealloc_ok ptr20 64 gid0 ma0 m0 paFloor saFloor rp4 rs4
        have hpure_d1 : ptr20 = ptr20 ∧ ptr20 ≠ 0#64 := ⟨rfl, hp20_ne⟩
        sym_call hdealloc1
        have hsimd12 := savedSimd_of_cs hsimd11 ‹CalleeSavedPreserved _ _›
        -- +0x1a0: bl __rust_dealloc(ptr27, 1569, 1)
        refine reaches_forget_ptsTo ptr27 1569 (by sep_cancel; exact Entails.rfl) hpk_cons_len ?_
        sym_steps
        have hdealloc2 := pool.rust_dealloc_ok ptr27 1569 gid0 ma0 m0 paFloor saFloor rp4 rs4
        have hpure_d2 : ptr27 = ptr27 ∧ ptr27 ≠ 0#64 := ⟨rfl, hp27_ne⟩
        sym_call hdealloc2
        have hsimd13 := savedSimd_of_cs hsimd12 ‹CalleeSavedPreserved _ _›
        -- +0x1b4: bl __rust_dealloc(ptr26, 1568, 1)
        refine reaches_forget_ptsTo ptr26 1568 (by sep_cancel; exact Entails.rfl) hek_len ?_
        sym_steps
        have hdealloc3 := pool.rust_dealloc_ok ptr26 1568 gid0 ma0 m0 paFloor saFloor rp4 rs4
        have hpure_d3 : ptr26 = ptr26 ∧ ptr26 ≠ 0#64 := ⟨rfl, hp26_ne⟩
        sym_call hdealloc3
        have hsimd14 := savedSimd_of_cs hsimd13 ‹CalleeSavedPreserved _ _›
        refine reaches_inspect_regs fun rbTail hrbTail => ?_
        -- Reclaim id4 (sp'+40, 4B) + tail20 (sp'+44, 20B) -> ptsToUninit (sp'+40) 24,
        -- and reclaim 3-slice array (sp'+64, 48B) -> ptsToUninit (sp'+64) 24 ∗ ptsToUninit (sp'+88) 24
        refine reaches_forget_ptsTo ((rb.sp - 208#64) + 40#64) 4
          (by sep_cancel; exact Entails.rfl) hle32_len ?_
        refine reaches_merge_uninit ((rb.sp - 208#64) + 40#64) 4 20 (by decide)
          (by rw [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
        refine reaches_forget_vecHdr24 ((rb.sp - 208#64) + 64#64) _ _ _
          (by simp only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl,
                show (64#64 : BitVec 64) + 16#64 = 80#64 from rfl]; sep_cancel; exact Entails.rfl) ?_
        refine reaches_forget_vecHdr24 ((rb.sp - 208#64) + 88#64) _ _ _
          (by simp only [BitVec.add_assoc, show (88#64 : BitVec 64) + 8#64 = 96#64 from rfl,
                show (88#64 : BitVec 64) + 16#64 = 104#64 from rfl]; sep_cancel; exact Entails.rfl) ?_
        -- Repack SignedPreKeyRecordStructureOwn and frame it across the +0x1b8 tail
        have hpk_pack :
            (ptsToU64 rb.x4 dqRec (BitVec.ofNat 64 pkCap) ∗
              ptsToU64 (rb.x4 + 8#64) dqRec pkPtr ∗
              ptsToU64 (rb.x4 + 16#64) dqRec 1569#64 ∗
              ptsTo pkPtr dqRec [8#8] ∗ ptsTo (pkPtr + 1#64) dqRec ekRaw ∗
              if dqRec = .full then
                ptsToUninit (pkPtr + 1569#64) (pkCap - 1569) ∗ MallocngBlock γ pkPtr pkCap
              else emp) ⊢
            RustVecU8Own (MallocngBlock γ) rb.x4 dqRec rec.publicKey := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro _ pkCap)
          refine Entails.trans ?_ (sepExists_intro _ pkPtr)
          simp only [hpkcap_ne, ↓reduceIte, hpk_eq, show (8#8 :: ekRaw).length = 1569 by simp [hek_len]]
          refine pure_sepConj_intro_left ⟨hpk24, by rw [← hpk_len]; exact hpk_le_cap, hpkcap63, hpk_ne, hpk_bnd⟩ ?_
          rw [hpk_cons]; sep_cancel
        have hsig_pack :
            (ptsToU64 (rb.x4 + 48#64) dqRec (BitVec.ofNat 64 sigCap) ∗
              ptsToU64 (rb.x4 + 56#64) dqRec sigPtr ∗
              ptsToU64 (rb.x4 + 64#64) dqRec 64#64 ∗
              ptsTo sigPtr dqRec rec.signature ∗
              if dqRec = .full then
                ptsToUninit (sigPtr + 64#64) (sigCap - 64) ∗ MallocngBlock γ sigPtr sigCap
              else emp) ⊢
            RustVecU8Own (MallocngBlock γ) (rb.x4 + 48#64) dqRec rec.signature := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro _ sigCap)
          refine Entails.trans ?_ (sepExists_intro _ sigPtr)
          simp only [hsigcap_ne, ↓reduceIte, hsig_len, BitVec.add_assoc,
            show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl,
            show (48#64 : BitVec 64) + 16#64 = 64#64 from rfl]
          exact pure_sepConj_intro_left ⟨hsig24, by rw [← hsig_len]; exact hsig_le_cap, hsigcap63, hsig_ne, hsig_bnd⟩
            (by sep_cancel)
        have hrec_pack :
            (RustVecU8Own (MallocngBlock γ) rb.x4 dqRec rec.publicKey ∗
              RustVecU8Own (MallocngBlock γ) (rb.x4 + 24#64) dqRec rec.privateKey ∗
              RustVecU8Own (MallocngBlock γ) (rb.x4 + 48#64) dqRec rec.signature ∗
              ptsToU64 (rb.x4 + 72#64) dqRec rec.timestamp ∗
              ptsToU32 (rb.x4 + 80#64) dqRec rec.id ∗
              ptsTo (rb.x4 + 84#64) dqRec pad4) ⊢
            SignedPreKeyRecordStructureOwn (MallocngBlock γ) rb.x4 dqRec rec := by
          dsimp only [SignedPreKeyRecordStructureOwn]
          refine Entails.trans ?_ (sepExists_intro _ pad4)
          exact pure_sepConj_intro_left ⟨hrec88, hpad4_len⟩ (by sep_cancel)
        sep_rw [hpk_pack]; sep_rw [hsig_pack]; sep_rw [hrec_pack]
        have hsimd_tail : SavedSimd rb rbTail := by
          rw [hrbTail]
          exact { d8_eq := hsimd14.d8_eq, d9_eq := hsimd14.d9_eq,
                  d10_eq := hsimd14.d10_eq, d11_eq := hsimd14.d11_eq,
                  d12_eq := hsimd14.d12_eq, d13_eq := hsimd14.d13_eq,
                  d14_eq := hsimd14.d14_eq, d15_eq := hsimd14.d15_eq }
        have htail := cli_pub_kyber_tail_1b8_ok hplK hctxK pool rb pathPtr pathLen dqSub
          changed subdirBytes (le32 rec.id ++ rec.publicKey ++ rec.signature) rec.id sretPad40
          gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          hsret48 hsretPad40 hsub_bnd hsub64 hch256 hphys_sum hslots_sum hsp hsp_bound
          rbTail (by rw [hrbTail]) (by rw [hrbTail]) (by rw [hrbTail]) (by rw [hrbTail])
          (by rw [hrbTail]) hsimd_tail
        refine Reaches.mono_pre ?_ (Reaches.mono_post ?_
          (Reaches.frame (SignedPreKeyRecordStructureOwn (MallocngBlock γ) rb.x4 dqRec rec) htail))
        · rw [hx3, hpk_eq]; sep_perm
        · intro pc'
          rw [AtomSep.sepConj_assoc]
          refine AtomSep.sepConj_mono_right _ ?_
          rw [AtomSep.sepExists_sepConj_left]
          refine AtomSep.sepExists_mono fun rb' => ?_
          rw [AtomSep.sepConj_assoc]
          exact AtomSep.pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs (by rw [hpk_eq]; sep_perm)

/-- Pooled `PublicFiles::kyber_pre_key` atom contract on `DeserHeap0` (`C11`). -/
theorem cli_pub_kyber_pre_key_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPublicFilesKyberPreKeyAtom.id) ctx
      (cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
        pathLen dqSub dqRec changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  cli_pub_kyber_pre_key_deser_atom_impl hplR hplK hctxS hctxK hrt pool pool.kem_pub_key_len_ok
    sretPtr pubDirPtr pathPtr subdirPtr recPtr pathLen dqSub dqRec changed subdirBytes rec
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `PublicFiles::kyber_pre_key` contract (`0-sorry` wrapper). -/
theorem cli_pub_kyber_pre_key_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliPublicFilesKyberPreKeySym) ctx
      (cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
        pathLen dqSub dqRec changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pub_kyber_pre_key]
  exact cli_pub_kyber_pre_key_deser_atom_ok hplR hplK hctxS hctxK hrt pool sretPtr pubDirPtr
    pathPtr subdirPtr recPtr pathLen dqSub dqRec changed subdirBytes rec
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- `0-sorry` assembly of `CliKeygenAtomContracts` from `C07`–`C11`. -/
theorem cli_keygen_atom_contracts_of_parts
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hvarint : ∀ val vecPtr bufPtr cap bs,
      val.toNat < 2 ^ 63 →
      AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
        (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (hspkEnc : ∀ sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
        (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs))
    (hkpkNew : ∀ sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyNewAtom.id) ctx
        (cliKyberPreKeyNewDeserSpec γ pl sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig
          gid0 ma0 m0 paF saF rp rs))
    (hopkSave : ∀ sretPtr dirPtr pathPtr recPtr pathLen dqRec ch id recId pubB privB
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliOneTimePreKeyFilesSaveAtom.id) ctx
        (cliOneTimePreKeyFilesSaveDeserSpec γ pl sretPtr dirPtr pathPtr recPtr pathLen dqRec
          ch id recId pubB privB gid0 ma0 m0 paF saF rp rs))
    (hkpkOt : ∀ sretPtr kfPtr pathPtr recPtr pathLen dqRec ch id rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveOneTimeAtom.id) ctx
        (cliKyberPreKeyFilesSaveOneTimeDeserSpec γ pl sretPtr kfPtr pathPtr recPtr pathLen dqRec
          ch id rec gid0 ma0 m0 paF saF rp rs))
    (hkpkLr : ∀ sretPtr kfPtr pathPtr recPtr pathLen dqRec ch rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveLastResortAtom.id) ctx
        (cliKyberPreKeyFilesSaveLastResortDeserSpec γ pl sretPtr kfPtr pathPtr recPtr pathLen dqRec
          ch rec gid0 ma0 m0 paF saF rp rs))
    (hpubOpk : ∀ sretPtr pubDirPtr pathPtr recPtr pathLen dqRec ch pk privB id
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id) ctx
        (cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen dqRec
          ch pk privB id gid0 ma0 m0 paF saF rp rs)) :
    CliKeygenAtomContracts onExit pl ctx γ where
  encode_varint_ok := hvarint
  spk_encode_to_vec_ok := hspkEnc
  kyber_pre_key_new_ok := hkpkNew
  opk_save_ok := hopkSave
  kpk_save_one_time_ok := hkpkOt
  kpk_save_last_resort_ok := hkpkLr
  pub_one_time_pre_key_ok := hpubOpk
  pub_kyber_pre_key_ok :=
    cli_pub_kyber_pre_key_deser_atom_ok hplR hplK hctxS hctxK hrt pool

end LibsignalBinary.Proofs.Cli.KeygenPublicKyber
