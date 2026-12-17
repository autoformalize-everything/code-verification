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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `keygen` `DeserHeap0` OOM Pool Budgets, Placement, Loaded Context, & Pooled Leaf Specs (`Cli.KeygenPoolDefs`)

Defines the `0-sorry` full-range `DeserHeap0` entry theorem (`enter_deserHeap0_keygen`),
zero-loss `rust_dealloc` bridge (`rust_dealloc_deserHeap0_sym_ok`), static placement & loaded
context (`CliKeygenPlacement`, `CliKeygenLoadedCtx`) for the 8 new `CliAtoms`, and pooled
`DeserHeap0` `AbiSpec`s + `KeygenPoolContracts` for existing CLI leaf helpers (`Dir::put`,
`RawVec::grow_one`, `stores::{decimal,path,address_text}`, `slice::concat`,
`RawVecInner::do_reserve_and_handle`, `kem::Key<Public>::{deserialize,serialize}`,
`str::to_owned`, `write_file`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPoolDefs

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName AbiSpec AbiCallOk
  CodeAtomLoaded ptsTo ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngBlock MallocngHeapPAt Gib2IfacePred maxHeapPhysInit
  mkMallocngIfaceGib2 freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ GroupDesc)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustReallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn RustVecU8Own ResultNeg2Own
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64 poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (
  poolAllocSlots6400 DeserPoolBPred deserPoolPredCore_init
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserPoolHeap DeserHeap0 mkDeserPoolIface mkDeserPoolIface_ctx deserPoolHeap_absorb deserHeap0_mono
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rdlReallocDeserReqSpec
  rust_alloc_deserHeap0_sym_ok rust_realloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  CliAllocIface abiCallOk_of_pointwise cliRdlReallocSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes addressTextBytes kemPublicKeyDecode CliAddressRef DirOwn
)
open LibsignalBinary.Proofs.Cli.IoDefs (writeFileOkSpec)
open LibsignalBinary.Proofs.Cli.StoresDefs (BoxSliceRegsOwn dirUpsert)
open LibsignalBinary.Proofs.Cli.ParseDefs (kemPublicKeyLengthSym kemPublicKeyLengthSpec)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliDoReserveAtom growOneDirEntryAtom strToOwnedAtom rawVecGrowOneCap
)
open LibsignalBinary.Generated.Cli (
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (cliSliceConcatAtom)
open LibsignalBinary.Proofs.Cli.IoBase (writeFileSym)

/-! ## 1. `DeserHeap0` Pool Budget Constants & Entry / Zero-Loss Dealloc Bridges -/

/-- Total physical-memory slice reserved from the `1 GiB` `.gib2` heap for `keygen(n ≤ 100)` +
`Stores::commit(409)` (`96 MiB`, leaving `> 920 MiB` free for `main` startup and `coins` read). -/
@[expose] def KEYGEN_POOL_PHYS : Nat := 96 * 1024 * 1024

/-- Total VMA-slot slice reserved from `130,800` slots for `keygen(n ≤ 100)` + `commit(409)`. -/
@[expose] def KEYGEN_POOL_SLOTS : Nat := 8500

/-- Usable amortized physical-byte pool inside `DeserHeap0` after the `24 MiB` warmup reserve
(`72 MiB = 75,497,472` B). -/
@[expose] def KEYGEN_REM_PHYS : Nat := 72 * 1024 * 1024

/-- Usable amortized `1/6400`-slot pool inside `DeserHeap0` after the `512`-slot warmup reserve
(`7,988 × 6,400 = 51,123,200`). -/
@[expose] def KEYGEN_REM_SLOTS6400 : Nat := 7988 * 6400

/-- Generous amortized physical-byte budget for the `keygen` prelude (`identity`, `public.identity`,
X25519 SPK `1`, Kyber-1024 last-resort `1`). -/
@[expose] def PRELUDE_POOL_PHYS : Nat := 4 * 1024 * 1024

/-- Generous amortized `1/6400`-slot budget for the `keygen` prelude. -/
@[expose] def PRELUDE_POOL_SLOTS6400 : Nat := 4000000

/-- Per-iteration amortized physical-byte budget for `for i in 1..=n` (`600,000` B/iter: `130k`
OPK half + `470k` Kyber half; `60 MB` at `n = 100`). -/
@[expose] def ITER_POOL_PHYS : Nat := 600000

/-- Per-iteration amortized `1/6400`-slot budget for `for i in 1..=n` (`420,000` / `6,400` ≈
`65.6` VMA slots/iter: `65k` OPK half + `355k` Kyber half; `6,563` slots at `n = 100`). -/
@[expose] def ITER_POOL_SLOTS6400 : Nat := 420000

/-- Per-file amortized physical-byte budget for `Stores::commit` under `DeserHeap0` (`2,048` B/file;
covers `path` `String` + NUL-terminated `CString`). -/
@[expose] def COMMIT_POOL_ENTRY_PHYS : Nat := 2048

/-- Per-file amortized `1/6400`-slot budget for `Stores::commit` under `DeserHeap0`. -/
@[expose] def COMMIT_POOL_ENTRY_SLOTS6400 : Nat := 2048

/-- Maximum buffered file count across all 8 `Stores` dirs for `keygen(n ≤ 100)` (`4 * 100 + 9`). -/
@[expose] def KEYGEN_MAX_COMMIT_ENTRIES : Nat := 409

/-- `KEYGEN_REM_PHYS` covers the prelude, `100` loop iterations, and `409` committed files with
`> 24 MiB` of spare headroom. -/
theorem keygen_total_pool_phys_le :
    PRELUDE_POOL_PHYS + 100 * ITER_POOL_PHYS + KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_PHYS ≤
      KEYGEN_REM_PHYS := by
  decide

/-- `KEYGEN_REM_SLOTS6400` covers the prelude, `100` loop iterations, and `409` committed files
with `> 2,800` VMA slots of spare headroom. -/
theorem keygen_total_pool_slots_le :
    PRELUDE_POOL_SLOTS6400 + 100 * ITER_POOL_SLOTS6400 +
      KEYGEN_MAX_COMMIT_ENTRIES * COMMIT_POOL_ENTRY_SLOTS6400 ≤ KEYGEN_REM_SLOTS6400 := by
  decide

/-- Enter full-range `.gib2` `DeserHeap0` for `keygen(n ≤ 100) + Stores::commit(409)` by carving
`KEYGEN_POOL_PHYS` (`96 MiB`) and `KEYGEN_POOL_SLOTS` (`8,000` slots) from `MallocngHeapPAt .gib2`. -/
theorem enter_deserHeap0_keygen (γ : GName) (pl : LinkPlacement)
    {physAvail slotsAvail : Nat}
    (hp_av : KEYGEN_POOL_PHYS ≤ physAvail) (hs_av : KEYGEN_POOL_SLOTS ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 ma0 m0 : Nat,
        DeserHeap0 γ pl gid0 ma0 m0
          (physAvail - KEYGEN_POOL_PHYS) (slotsAvail - KEYGEN_POOL_SLOTS)
          KEYGEN_REM_PHYS KEYGEN_REM_SLOTS6400 := by
  unfold DeserHeap0 DeserPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  have hwp : DESER_WARMUP_PHYS = 25165824 := rfl
  have hws : DESER_WARMUP_SLOTS64 = 32768 := rfl
  have hkp : KEYGEN_POOL_PHYS = 100663296 := rfl
  have hks : KEYGEN_POOL_SLOTS = 8500 := rfl
  have hrp : KEYGEN_REM_PHYS = 75497472 := rfl
  have hrs : KEYGEN_REM_SLOTS6400 = 51123200 := rfl
  let paFloor := physAvail - KEYGEN_POOL_PHYS
  let saFloor := slotsAvail - KEYGEN_POOL_SLOTS
  have hp_need : DESER_WARMUP_PHYS + (paFloor + KEYGEN_REM_PHYS) ≤ physAvail := by
    dsimp only [paFloor]; omega
  have hs_need : 512 + (6400 * saFloor + KEYGEN_REM_SLOTS6400 + 6399) / 6400 ≤ slotsAvail := by
    dsimp only [saFloor]; omega
  let pe1 := pe + (physAvail - (DESER_WARMUP_PHYS + (paFloor + KEYGEN_REM_PHYS)))
  let se1 := se + (slotsAvail - (512 + (6400 * saFloor + KEYGEN_REM_SLOTS6400 + 6399) / 6400))
  let pe2 := pe1 + DESER_WARMUP_PHYS + (paFloor + KEYGEN_REM_PHYS)
  let se2 := se1 + 512 + (6400 * saFloor + KEYGEN_REM_SLOTS6400 + 6399) / 6400
  have hP : DeserPoolBPred st.nextGroupId st.metaAreas.length
      (st.groups.length + freeMetaSupply st) 0 0
      (paFloor + KEYGEN_REM_PHYS) (6400 * saFloor + KEYGEN_REM_SLOTS6400)
      st 0 pe2 0 se2 := by
    unfold DeserPoolBPred; rw [Nat.add_zero, Nat.add_zero]
    exact ⟨deserPoolPredCore_init hinv, by unfold Gib2IfacePred at hgib ⊢; omega⟩
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st.metaAreas.length)
  refine Entails.trans ?_ (sepExists_intro _ (st.groups.length + freeMetaSupply st))
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hcap' : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      0 + pe2 ≤ maxHeapPhysInit .gib2 := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap', hP⟩ ?_
  rw [show 0 + pe2 = physAvail + pe by omega, show 0 + se2 = slotsAvail + se by omega]
  exact Entails.rfl

/-- Zero-budget-loss `__rust_dealloc` specification directly on `DeserHeap0`. -/
@[expose] def rustDeallocDeserSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1680
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

#derive_abi_frames rustDeallocDeserSpec

/-- `__rust_dealloc` preserves `DeserHeap0` with zero budget loss (`0-sorry`). -/
theorem rust_dealloc_deserHeap0_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let mPool := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400
  have hmPool : ctx ⊢ mPool.Ctx := by
    dsimp only [mPool]; rw [mkDeserPoolIface_ctx]; exact hm
  have hraw := rust_dealloc_block_in_runtime_ctx mPool ptr req 0 0 hplR hrt hmPool
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec mPool.Heap mPool.Block ptr req 0 0 mPool.freeStackNeed)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec, mPool, mkDeserPoolIface, DeserHeap0]
      exact Entails.rfl)
    (fun _ _ => ?_) hraw
  dsimp only [freeBlockBudgetSpec, rustDeallocDeserSpec, mPool, mkDeserPoolIface]
  exact deserPoolHeap_absorb γ pl (Nat.zero_le _) (Nat.zero_le _)

/-- Canonical `CliAllocIface` instance for full-range `.gib2` `DeserHeap0`. -/
@[expose] def cliAllocOfDeserHeap0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    CliAllocIface onExit pl ctx where
  Heap := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
  Block := MallocngBlock γ
  maxReq := 2 ^ 30
  maxReq_le := by decide
  allocPhys := poolAllocPhys
  allocSlots := poolAllocSlots6400
  reallocPhys := poolAllocPhys
  reallocSlots := poolAllocSlots6400
  freeRefund := fun _ => 0
  allocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  Heap_mono := fun hp hs => deserHeap0_mono γ pl hp hs
  alloc_ok rp rs := abiCallOk_of_pointwise fun rb =>
    ⟨rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor rb.x0.toNat rp rs,
      Nat.le_refl _,
      by
        dsimp only [LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec, rdlAllocDeserReqSpec]
        exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
          pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6⟩ Entails.rfl,
      fun _ => Entails.rfl,
      rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        hplR hrt hm gid0 ma0 m0 paFloor saFloor rb.x0.toNat rp rs⟩
  realloc_ok ptr bs oldReq rp rs := abiCallOk_of_pointwise fun rb =>
    ⟨rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat rp rs,
      Nat.le_refl _,
      by
        dsimp only [cliRdlReallocSpec, rdlReallocDeserReqSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h3, h4, rfl, h2, h5, h6, h7, h8, h9, h10⟩ Entails.rfl,
      fun _ => Entails.rfl,
      rust_realloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        hplR hrt hm ptr bs gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat rp rs⟩
  dealloc_ok ptr req rp rs :=
    rust_dealloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplR hrt hm ptr req gid0 ma0 m0 paFloor saFloor rp rs

/-! ## 2. Atom Abbreviations for Existing CLI Leaf Helpers (`C01` & `C02`) -/

abbrev cliDirPutStringAtom :=
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
abbrev cliDirPutStrAtom :=
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom
abbrev cliDecimalAtom :=
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
abbrev cliPathAtom :=
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
abbrev cliAddressTextAtom :=
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
abbrev cliKemPubDeserializeAtom :=
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliKemPubSerializeAtom :=
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 3. Pooled `DeserHeap0` `AbiSpec`s for Existing CLI Leaf Helpers (`C01` & `C02`) -/

/-- Amortized physical-byte charge of `Dir::put::<String>` on a `changed` vector of length `len`. -/
@[expose] def dirPutStringPoolPhys (len : Nat) : Nat :=
  let growReq := 48 * rawVecGrowOneCap len
  Nat.max (poolAllocPhys 192) (poolAllocPhys growReq)

/-- Amortized `1/6400`-slot charge of `Dir::put::<String>` on a `changed` vector of length `len`. -/
@[expose] def dirPutStringPoolSlots6400 (len : Nat) : Nat :=
  let growReq := 48 * rawVecGrowOneCap len
  Nat.max (poolAllocSlots6400 192) (poolAllocSlots6400 growReq)

/-- Amortized physical-byte charge of `Dir::put::<&str>` on key length `kLen` and `changed` length `len`. -/
@[expose] def dirPutStrPoolPhys (kLen len : Nat) : Nat :=
  poolAllocPhys kLen + dirPutStringPoolPhys len

/-- Amortized `1/6400`-slot charge of `Dir::put::<&str>`. -/
@[expose] def dirPutStrPoolSlots6400 (kLen len : Nat) : Nat :=
  poolAllocSlots6400 kLen + dirPutStringPoolSlots6400 len

/-- Amortized physical-byte charge of `stores::decimal(u32)` (`≤ 10` ASCII digits). -/
@[expose] def DECIMAL_POOL_PHYS : Nat := 1024

/-- Amortized `1/6400`-slot charge of `stores::decimal(u32)`. -/
@[expose] def DECIMAL_POOL_SLOTS6400 : Nat := 1024

/-- Amortized physical-byte charge of `stores::path(dir, name)` (3-alloc budget covering
`dir.to_owned()`, `push('/')` to `cap1 = max 8 (2 * dirLen)`, and optional `push_str(name)` grow). -/
@[expose] def pathPoolPhys (dirLen nameLen : Nat) : Nat :=
  let cap1 := Nat.max 8 (2 * dirLen)
  poolAllocPhys dirLen + poolAllocPhys cap1 +
    if dirLen + 1 + nameLen ≤ cap1 then 0
    else poolAllocPhys (Nat.max (2 * cap1) (dirLen + 1 + nameLen))

/-- Amortized `1/6400`-slot charge of `stores::path(dir, name)`. -/
@[expose] def pathPoolSlots6400 (dirLen nameLen : Nat) : Nat :=
  let cap1 := Nat.max 8 (2 * dirLen)
  poolAllocSlots6400 dirLen + poolAllocSlots6400 cap1 +
    if dirLen + 1 + nameLen ≤ cap1 then 0
    else poolAllocSlots6400 (Nat.max (2 * cap1) (dirLen + 1 + nameLen))

/-- Amortized physical-byte charge of `stores::address_text(addr)` (`nameLen ≤ 8180`). -/
@[expose] def addressTextPoolPhys (nameLen : Nat) : Nat :=
  DECIMAL_POOL_PHYS + poolAllocPhys nameLen + poolAllocPhys (Nat.max 8 (2 * nameLen))

/-- Amortized `1/6400`-slot charge of `stores::address_text(addr)`. -/
@[expose] def addressTextPoolSlots6400 (nameLen : Nat) : Nat :=
  DECIMAL_POOL_SLOTS6400 + poolAllocSlots6400 nameLen + poolAllocSlots6400 (Nat.max 8 (2 * nameLen))

/-- Pooled `<RawVec<(String, Vec<u8>)>>::grow_one` fresh (`cap = 0 → 4`) spec on `DeserHeap0`. -/
@[expose] def growOneDirEntryFreshDeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4880
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      poolAllocPhys 192 ≤ remPhys ∧ poolAllocSlots6400 192 ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 192 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 192 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr 192 ∗ MallocngBlock γ newPtr 192 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 192) (remSlots6400 - poolAllocSlots6400 192)

#derive_abi_frames growOneDirEntryFreshDeserSpec

/-- Pooled `<RawVec<(String, Vec<u8>)>>::grow_one` realloc (`oldCap → max (2*oldCap) 4`) spec on
`DeserHeap0`. -/
@[expose] def growOneDirEntryGrowDeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4960
  pre := fun rb =>
    let oldReq := 48 * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := 48 * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ oldPtr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap
    let newReq := 48 * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

#derive_abi_frames growOneDirEntryGrowDeserSpec

/-- Pooled `<str as ToOwned>::to_owned` specification on `DeserHeap0`. -/
@[expose] def strToOwnedDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 64 + 4880
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      1 ≤ bs.length ∧ bs.length ≤ 2 ^ 30 ∧
      poolAllocPhys bs.length ≤ remPhys ∧ poolAllocSlots6400 bs.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo strPtr dqStr bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    RustVecU8Own (MallocngBlock γ) sretPtr .full bs ∗
    ptsTo strPtr dqStr bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys bs.length) (remSlots6400 - poolAllocSlots6400 bs.length)

#derive_abi_frames strToOwnedDeserSpec

/-- Pooled `Dir::put::<String>(dirPtr @ x0, keyStringPtr @ x1, valVecPtr @ x2)` on `DeserHeap0`. -/
@[expose] def dirPutStringDeserSpec (γ : GName) (pl : LinkPlacement)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 240 + 4960
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyStringPtr ∧ rb.x2 = valVecPtr ∧
      growReq ≤ 2 ^ 30 ∧
      dirPutStringPoolPhys changed.length ≤ remPhys ∧
      dirPutStringPoolSlots6400 changed.length ≤ remSlots6400⌝ ∗
    DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full changed ∗
    RustVecU8Own (MallocngBlock γ) keyStringPtr .full nameBytes ∗
    RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsToUninit keyStringPtr 24 ∗ ptsToUninit valVecPtr 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - dirPutStringPoolPhys changed.length)
      (remSlots6400 - dirPutStringPoolSlots6400 changed.length)

#derive_abi_frames dirPutStringDeserSpec

/-- Pooled `Dir::put::<&str>(dirPtr @ x0, keyPtr @ x1, keyLen @ x2, valVecPtr @ x3)` on `DeserHeap0`. -/
@[expose] def dirPutStrDeserSpec (γ : GName) (pl : LinkPlacement)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 224 + 4960
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 nameBytes.length ∧
      rb.x3 = valVecPtr ∧ keyPtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      1 ≤ nameBytes.length ∧ nameBytes.length ≤ 2 ^ 30 ∧ growReq ≤ 2 ^ 30 ∧
      dirPutStrPoolPhys nameBytes.length changed.length ≤ remPhys ∧
      dirPutStrPoolSlots6400 nameBytes.length changed.length ≤ remSlots6400⌝ ∗
    DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full changed ∗
    ptsTo keyPtr dqKey nameBytes ∗
    RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsTo keyPtr dqKey nameBytes ∗ ptsToUninit valVecPtr 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - dirPutStrPoolPhys nameBytes.length changed.length)
      (remSlots6400 - dirPutStrPoolSlots6400 nameBytes.length changed.length)

#derive_abi_frames dirPutStrDeserSpec

/-- Pooled `libsignal_cli::stores::decimal(sretPtr @ x0, id @ w1) -> String` on `DeserHeap0`. -/
@[expose] def decimalDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr : BitVec 64) (id : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 960 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1.truncate 32 = id ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      DECIMAL_POOL_PHYS ≤ remPhys ∧ DECIMAL_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    RustVecU8Own (MallocngBlock γ) sretPtr .full (decimalBytes id.toNat) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - DECIMAL_POOL_PHYS) (remSlots6400 - DECIMAL_POOL_SLOTS6400)

#derive_abi_frames decimalDeserSpec

/-- Pooled `libsignal_cli::stores::path(sretPtr @ x0, dirPtr @ x1, dirLen @ x2, namePtr @ x3,
nameLen @ x4)` on `DeserHeap0`. -/
@[expose] def pathDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 240 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
      pathPoolPhys dirBytes.length nameBytes.length ≤ remPhys ∧
      pathPoolSlots6400 dirBytes.length nameBytes.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    RustVecU8Own (MallocngBlock γ) sretPtr .full (pathBytes dirBytes nameBytes) ∗
    ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - pathPoolPhys dirBytes.length nameBytes.length)
      (remSlots6400 - pathPoolSlots6400 dirBytes.length nameBytes.length)

#derive_abi_frames pathDeserSpec

/-- Pooled `libsignal_cli::stores::address_text(sretPtr @ x0, addrPtr @ x1) -> String` on
`DeserHeap0`. -/
@[expose] def addressTextDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1088 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = addrPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      nameBytes.length ≤ 8180 ∧
      addressTextPoolPhys nameBytes.length ≤ remPhys ∧
      addressTextPoolSlots6400 nameBytes.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ CliAddressRef (MallocngBlock γ) addrPtr dqAddr nameBytes devId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    RustVecU8Own (MallocngBlock γ) sretPtr .full (addressTextBytes nameBytes devId) ∗
    CliAddressRef (MallocngBlock γ) addrPtr dqAddr nameBytes devId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - addressTextPoolPhys nameBytes.length)
      (remSlots6400 - addressTextPoolSlots6400 nameBytes.length)

#derive_abi_frames addressTextDeserSpec

/-- Pooled 2-slice `<[&[u8]] as Concat<u8>>::concat` on `DeserHeap0`. -/
@[expose] def sliceConcat2DeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac)
    (b0 b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 128 + 4880
  pre := fun rb =>
    let tot := b0.length + b1.length
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicesPtr ∧ rb.x2 = 2#64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
      p0.toNat + b0.length ≤ 2 ^ 64 ∧ p1.toNat + b1.length ≤ 2 ^ 64 ∧
      tot ≤ 2 ^ 30 ∧
      poolAllocPhys tot ≤ remPhys ∧ poolAllocSlots6400 tot ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS (BitVec.ofNat 64 b0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
    ptsTo p0 dq0 b0 ∗ ptsTo p1 dq1 b1 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let tot := b0.length + b1.length
    RustVecU8Own (MallocngBlock γ) sretPtr .full (b0 ++ b1) ∗
    ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS (BitVec.ofNat 64 b0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
    ptsTo p0 dq0 b0 ∗ ptsTo p1 dq1 b1 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys tot) (remSlots6400 - poolAllocSlots6400 tot)

#derive_abi_frames sliceConcat2DeserSpec

/-- Pooled `cliDoReserveAtom` fresh (`cap = 0`, `u8` elements) specification on `DeserHeap0`. -/
@[expose] def cliDoReserveFreshU8DeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 128 + 4880
  pre := fun rb =>
    let newCap := Nat.max 8 (len + add)
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2 = BitVec.ofNat 64 add ∧
      rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ len + add ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newCap := Nat.max 8 (len + add)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ MallocngBlock γ newPtr newCap ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)

#derive_abi_frames cliDoReserveFreshU8DeserSpec

/-- Pooled `cliDoReserveAtom` grow (`oldCap ≥ 1`, `u8` elements) specification on `DeserHeap0`. -/
@[expose] def cliDoReserveGrowU8DeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 128 + 4960
  pre := fun rb =>
    let newCap := Nat.max 8 (Nat.max (2 * oldCap) (len + add))
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2 = BitVec.ofNat 64 add ∧
      rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧ oldCap < len + add ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    MallocngBlock γ oldPtr oldCap ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newCap := Nat.max 8 (Nat.max (2 * oldCap) (len + add))
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      MallocngBlock γ newPtr newCap ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)

#derive_abi_frames cliDoReserveGrowU8DeserSpec

/-- Pooled `<kem::Key<Public>>::deserialize` (`cliKemPubDeserializeAtom`) on `DeserHeap0`. -/
@[expose] def kemPublicKeyDeserializeDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 48 + 4880
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      poolAllocPhys 1568 ≤ remPhys ∧ poolAllocSlots6400 1568 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ResultNeg2Own (MallocngBlock γ) 16 (RustBoxSliceOwn (MallocngBlock γ)) sretPtr .full
      (kemPublicKeyDecode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 1568) (remSlots6400 - poolAllocSlots6400 1568)

#derive_abi_frames kemPublicKeyDeserializeDeserSpec

/-- Pooled `<kem::Key<Public>>::serialize` (`cliKemPubSerializeAtom`) on `DeserHeap0`. -/
@[expose] def kemPublicKeySerializeDeserSpec (γ : GName) (pl : LinkPlacement)
    (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 48 + 4880
  pre := fun rb =>
    let outLen := 1 + rawBs.length
    ⌜rb.x0 = rawPtr ∧ rb.x1 = BitVec.ofNat 64 rawBs.length ∧
      rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ 2 ^ 30 ∧
      poolAllocPhys outLen ≤ remPhys ∧ poolAllocSlots6400 outLen ≤ remSlots6400⌝ ∗
    ptsTo rawPtr dq rawBs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    let outLen := 1 + rawBs.length
    ptsTo rawPtr dq rawBs ∗
    BoxSliceRegsOwn (MallocngBlock γ) rb'.x0 rb'.x1 (0x08#8 :: rawBs) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys outLen) (remSlots6400 - poolAllocSlots6400 outLen)

#derive_abi_frames kemPublicKeySerializeDeserSpec

/-- Named-field contract bundle for `DeserHeap0` allocator shims and all pooled CLI leaf helpers
(`C01` + `C02`), consumed by `C07`–`C17` without cyclic imports. -/
structure KeygenPoolContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (γ : GName) : Prop where
  rust_alloc_ok :
    ∀ gid0 ma0 m0 paF saF req rp rs,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paF saF req rp rs)
  rust_realloc_ok :
    ∀ ptr bs gid0 ma0 m0 paF saF oldReq newReq rp rs,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paF saF oldReq newReq rp rs)
  rust_dealloc_ok :
    ∀ ptr req gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs)
  grow_one_dir_entry_fresh_ok :
    ∀ selfPtr oldPtr gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
        (growOneDirEntryFreshDeserSpec γ pl selfPtr oldPtr gid0 ma0 m0 paF saF rp rs)
  grow_one_dir_entry_grow_ok :
    ∀ selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
        (growOneDirEntryGrowDeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF rp rs)
  str_to_owned_ok :
    ∀ sretPtr strPtr dqStr bs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
        (strToOwnedDeserSpec γ pl sretPtr strPtr dqStr bs gid0 ma0 m0 paF saF rp rs)
  dir_put_string_ok :
    ∀ dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDirPutStringAtom.id) ctx
        (dirPutStringDeserSpec γ pl dirPtr pathPtr keyStringPtr valVecPtr pathLen
          changed nameBytes valBytes gid0 ma0 m0 paF saF rp rs)
  dir_put_str_ok :
    ∀ dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDirPutStrAtom.id) ctx
        (dirPutStrDeserSpec γ pl dirPtr pathPtr keyPtr valVecPtr pathLen dqKey
          changed nameBytes valBytes gid0 ma0 m0 paF saF rp rs)
  decimal_ok :
    ∀ sretPtr id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
        (decimalDeserSpec γ pl sretPtr id gid0 ma0 m0 paF saF rp rs)
  path_ok :
    ∀ sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliPathAtom.id) ctx
        (pathDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
          gid0 ma0 m0 paF saF rp rs)
  address_text_ok :
    ∀ sretPtr addrPtr dqAddr nameBytes devId gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliAddressTextAtom.id) ctx
        (addressTextDeserSpec γ pl sretPtr addrPtr dqAddr nameBytes devId
          gid0 ma0 m0 paF saF rp rs)
  slice_concat2_ok :
    ∀ sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1 gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
        (sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
          gid0 ma0 m0 paF saF rp rs)
  do_reserve_fresh_u8_ok :
    ∀ selfPtr oldPtr gid0 ma0 m0 paF saF len add rp rs,
      AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
        (cliDoReserveFreshU8DeserSpec γ pl selfPtr oldPtr gid0 ma0 m0 paF saF len add rp rs)
  do_reserve_grow_u8_ok :
    ∀ selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF len add rp rs,
      AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
        (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs
          gid0 ma0 m0 paF saF len add rp rs)
  kem_pub_key_len_ok :
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec
  kem_pub_deserialize_ok :
    ∀ sretPtr slicePtr dqSlice bs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
        (kemPublicKeyDeserializeDeserSpec γ pl sretPtr slicePtr dqSlice bs
          gid0 ma0 m0 paF saF rp rs)
  kem_pub_serialize_ok :
    ∀ rawPtr dq rawBs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKemPubSerializeAtom.id) ctx
        (kemPublicKeySerializeDeserSpec γ pl rawPtr dq rawBs gid0 ma0 m0 paF saF rp rs)
  write_file_ok :
    ∀ pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes,
      AbiCallOk onExit (pl.symAddr writeFileSym) ctx
        (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes)

end LibsignalBinary.Proofs.Cli.KeygenPoolDefs
