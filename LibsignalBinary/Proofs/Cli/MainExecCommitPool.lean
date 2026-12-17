/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.MainExecCommit1
import LibsignalBinary.Proofs.Cli.MainExecMain1

/-!
# Pooled `DeserHeap0` `Stores::commit` (`≤ 409` Files, `changed.length ≤ 256`) (`Cli.MainExecCommitPool`)

Verifies `Stores::commit` inside `mainAtom` (`+0x8ac .. +0xf74`) directly over full-range `.gib2`
`DeserHeap0`, handling up to `KEYGEN_MAX_COMMIT_ENTRIES = 409` buffered files (with up to `256`
entries per `Dir` and `StoresShortKeys st`) by instantiating the unified `CommitEnv` theorem
`MainExecMain1.main_stores_commit_gen` at `pool : KeygenPoolContracts`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecCommitPool

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Entails GName MachineRegs StackBelow
  ReachesAt emp ptsToUninit regsOwn fdCredit fsEntries
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (rawVecGrowCapGen)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rdlAllocDeserReqSpec rdlReallocDeserReqSpec)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  CliAllocIface abiCallOk_of_pointwise cliRdlReallocSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx DirChanges)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  totalStoresEntries commitStoresEntries CommitStoresValidBounded MainSimdPreserved
)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (
  CommitEnv reaches_here rawVecGrowCapGen_le_bound
)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (main_stores_commit_gen)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  COMMIT_POOL_ENTRY_PHYS COMMIT_POOL_ENTRY_SLOTS6400 KEYGEN_MAX_COMMIT_ENTRIES KeygenPoolContracts
)
open LibsignalBinary.Generated.Cli (mainAtom)

/-- Every queued filename key in a `Dir` with prefix length `dirLen` satisfies
`dirLen ≤ 32 ∧ dirLen + 1 + kv.1.length ≤ 63`, keeping all `Stores::commit` temporary path
allocations within the slotted `DeserHeap0` budget (`≤ 2,048` phys and `≤ 2,048` slots6400 per
entry, matching `COMMIT_POOL_ENTRY_{PHYS,SLOTS6400}`). -/
@[expose] def DirShortKeys (dirLen : Nat) (ch : DirChanges) : Prop :=
  dirLen ≤ 32 ∧ ∀ kv ∈ ch, dirLen + 1 + kv.1.length ≤ 63

/-- Every queued filename key across all 8 `Dir`s of `st` satisfies `DirShortKeys` for its
directory prefix length (`0, 10, 15, 23, 26, 17, 8, 6`). -/
@[expose] def StoresShortKeys (st : StoresState) : Prop :=
  DirShortKeys 0 st.identityOwn ∧ DirShortKeys 10 st.identityPeers ∧
  DirShortKeys 15 st.signed ∧ DirShortKeys 23 st.kyberOneTime ∧
  DirShortKeys 26 st.kyberLastResort ∧ DirShortKeys 17 st.oneTime ∧
  DirShortKeys 8 st.sessions ∧ DirShortKeys 6 st.pubDir

private theorem poolAllocPhys_le_384 {r : Nat} (h126 : r ≤ 126) : poolAllocPhys r ≤ 384 := by
  unfold poolAllocPhys; simp only [h126, ↓reduceIte]; split <;> omega

private theorem poolAllocSlots6400_le_625 {r : Nat} (h126 : r ≤ 126) :
    poolAllocSlots6400 r ≤ 625 := by
  unfold poolAllocSlots6400; simp only [h126, ↓reduceIte]
  split <;> [omega; (split <;> [omega; (split <;> omega)])]

private def cliAllocOfPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {γ : GName} (pool : KeygenPoolContracts onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat) : CliAllocIface onExit pl ctx where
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
        dsimp only [unifiedRdlAllocSpec, rdlAllocDeserReqSpec]
        exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
          pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6⟩ Entails.rfl,
      fun _ => Entails.rfl,
      pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor rb.x0.toNat rp rs⟩
  realloc_ok ptr bs oldReq rp rs := abiCallOk_of_pointwise fun rb =>
    ⟨rdlReallocDeserReqSpec γ pl ptr bs gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat rp rs,
      Nat.le_refl _,
      by
        dsimp only [cliRdlReallocSpec, rdlReallocDeserReqSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h3, h4, rfl, h2, h5, h6, h7, h8, h9, h10⟩ Entails.rfl,
      fun _ => Entails.rfl,
      pool.rust_realloc_ok ptr bs gid0 ma0 m0 paFloor saFloor oldReq rb.x3.toNat rp rs⟩
  dealloc_ok ptr req rp rs := pool.rust_dealloc_ok ptr req gid0 ma0 m0 paFloor saFloor rp rs

private def commitEnvOfPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {γ : GName} (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hmain : ctx ⊢ CodeAtomLoaded mainAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (gid0 ma0 m0 paFloor saFloor remCap : Nat) (hstack : 32768 ≤ remCap) :
    CommitEnv onExit pl ctx where
  alloc := cliAllocOfPool pool gid0 ma0 m0 paFloor saFloor
  hpl := hpl
  hctx := hctx
  hmain := hmain
  hrt := hrt
  entryPhys := COMMIT_POOL_ENTRY_PHYS
  entrySlots := COMMIT_POOL_ENTRY_SLOTS6400
  remCap := remCap
  KeyOk := fun d k => d ≤ 32 ∧ d + 1 + k.length ≤ 63
  hrem_alloc := by dsimp [cliAllocOfPool]; omega
  hrem_realloc := by dsimp [cliAllocOfPool]; omega
  hrem_free := by dsimp [cliAllocOfPool]; omega
  hrem_wf := by omega
  hmax_req := by dsimp [cliAllocOfPool]; decide
  hwrite := pool.write_file_ok
  hempty_budget k _ _ hk := by
    dsimp only [cliAllocOfPool, COMMIT_POOL_ENTRY_PHYS, COMMIT_POOL_ENTRY_SLOTS6400]
    have hp := poolAllocPhys_le_384 (by omega : k.length ≤ 126)
    have hs := poolAllocSlots6400_le_625 (by omega : k.length ≤ 126)
    omega
  hnonempty_budget d k _ hd32 _ hk := by
    dsimp only [cliAllocOfPool, COMMIT_POOL_ENTRY_PHYS, COMMIT_POOL_ENTRY_SLOTS6400]
    have hc1 : rawVecGrowCapGen 1 d (d + 1) ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
    have hp_d := poolAllocPhys_le_384 (by omega : d ≤ 126)
    have hp_c1 := poolAllocPhys_le_384 (by omega : rawVecGrowCapGen 1 d (d + 1) ≤ 126)
    have hs_d := poolAllocSlots6400_le_625 (by omega : d ≤ 126)
    have hs_c1 := poolAllocSlots6400_le_625 (by omega : rawVecGrowCapGen 1 d (d + 1) ≤ 126)
    by_cases hfit : d + 1 + k.length ≤ rawVecGrowCapGen 1 d (d + 1)
    · simp only [hfit, ↓reduceIte]; omega
    · simp only [hfit, ↓reduceIte]
      have hc2 : rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length) ≤ 126 :=
        rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
      have hp_c2 := poolAllocPhys_le_384 hc2
      have hs_c2 := poolAllocSlots6400_le_625 hc2
      omega

/-- Pooled `Stores::commit` (`mainAtom + 0x8ac .. +0xf74`) across all 8 `Dir`s of `StoresOwn` under
`DeserHeap0`, supporting up to `KEYGEN_MAX_COMMIT_ENTRIES = 409` files, `changed.length ≤ 256` per
directory, and `StoresShortKeys st` (`dir.length ≤ 32 ∧ dir.length + 1 + key.length ≤ 63`) (`C17`). -/
theorem stores_commit_deserHeap0_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hmain : ctx ⊢ CodeAtomLoaded mainAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rb : MachineRegs) (cstrBufPtr : BitVec 64) (pairsLen : Nat)
    (entries : FsPath → Option FsEntry) (st : StoresState)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 65536 ≤ rb0.sp.toNat)
    (hstack : 32768 ≤ remCap)
    (hvalid : CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES entries st)
    (hdir_le : st.identityOwn.length ≤ 256 ∧ st.identityPeers.length ≤ 256 ∧
      st.signed.length ≤ 256 ∧ st.kyberOneTime.length ≤ 256 ∧
      st.kyberLastResort.length ≤ 256 ∧ st.oneTime.length ≤ 256 ∧
      st.sessions.length ≤ 256 ∧ st.pubDir.length ≤ 256)
    (hshort : StoresShortKeys st)
    (hphys : totalStoresEntries st * COMMIT_POOL_ENTRY_PHYS ≤ remPhys)
    (hslots : totalStoresEntries st * COMMIT_POOL_ENTRY_SLOTS6400 ≤ remSlots6400)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr)
    (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (h25 : rb.x25 = (rb0.sp - 1248#64) + 0x1c8#64)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb) :
    let spF := rb0.sp - 1248#64
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x8ac#64) (pl.atomAddr mainAtom.id + 0xf74#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x18#64) 32 ∗
        ptsToUninit (spF + 0x40#64) 16 ∗
        ptsToUninit (spF + 0x58#64) 8 ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        StoresOwn pl (MallocngBlock γ) (spF + 0x1c8#64) .full st ∗
        openatCap ∗ fsEntries .full entries ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x19 = cstrBufPtr ∧ rb1.x22 = 0#64 ∧
          rb1.x24 = BitVec.ofNat 64 pairsLen ∧ rb1.x29 = rb0.sp - 96#64 ∧
          MainSimdPreserved rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x18#64) 32 ∗
        ptsToUninit (spF + 0x40#64) 16 ∗
        ptsToUninit (spF + 0x58#64) 8 ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        ptsToUninit (spF + 0x1c8#64) 320 ∗
        openatCap ∗ fsEntries .full (commitStoresEntries entries st) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - totalStoresEntries st * COMMIT_POOL_ENTRY_PHYS)
          (remSlots6400 - totalStoresEntries st * COMMIT_POOL_ENTRY_SLOTS6400)) := by
  dsimp only; unfold ReachesAt
  rcases hshort with ⟨⟨d0, k0⟩, ⟨d1, k1⟩, ⟨d2, k2⟩, ⟨d3, k3⟩, ⟨d4, k4⟩, ⟨d5, k5⟩, ⟨d6, k6⟩, ⟨d7, k7⟩⟩
  let E := commitEnvOfPool pool hpl hctx hmain hrt gid0 ma0 m0 paFloor saFloor remCap hstack
  refine AtomSep.Reaches.mono_pre (by dsimp only [E, commitEnvOfPool, cliAllocOfPool]; sep_perm)
    (main_stores_commit_gen E (rest := emp) hsp0_al (by omega) hvalid hdir_le
      ⟨fun kv h => ⟨d0, k0 kv h⟩, fun kv h => ⟨d1, k1 kv h⟩, fun kv h => ⟨d2, k2 kv h⟩,
       fun kv h => ⟨d3, k3 kv h⟩, fun kv h => ⟨d4, k4 kv h⟩, fun kv h => ⟨d5, k5 kv h⟩,
       fun kv h => ⟨d6, k6 kv h⟩, fun kv h => ⟨d7, k7 kv h⟩⟩
      hphys hslots hsp h19 h24 h25 h29 hsimd fun rb1 hs1 h19_1 h22_1 h24_1 h29_1 hsm1 =>
        reaches_here (Entails.trans ?_ (sepExists_intro _ rb1)))
  refine pure_sepConj_intro_left ⟨hs1, h19_1, h22_1, h24_1, h29_1, hsm1⟩ ?_
  exact Entails.trans (by dsimp only [E, commitEnvOfPool, cliAllocOfPool]; sep_perm) (sepConj_elim_right ctx _)

end LibsignalBinary.Proofs.Cli.MainExecCommitPool
