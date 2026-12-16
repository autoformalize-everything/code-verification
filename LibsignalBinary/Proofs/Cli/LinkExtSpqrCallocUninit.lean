/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng.Proofs.MallocImplSlotted
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a

/-!
# Uninitialized Full-Range `calloc` & `___rust_alloc_zeroed` (`Cli.LinkExtSpqrCallocUninit`)

Proves stripped-safe full-range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`) uninitialized `calloc`
(`callocUninitSpec`, `calloc_uninit_sym_ok_at`) and `___rust_alloc_zeroed`
(`cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails ptsTo ptsToU32 ptsToUninit
  CodeAtomLoaded RODataAtomLoaded AbiSpec AbiCallOk Reaches MachineRegs
  GName VaGranularity emp tpidrOwn emp_sepConj sepConj_emp
  bupd_intro bupd_mono bupd_frame_r ptsTo_uninit_of_full
  sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.SignalSession (Inputs)
open VerifiedLibraries.MuslRust (ErrnoOwn memsetAtom memsetUninitSpec memset_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngExtPlacement MallocngExtCodeCtx
  MallocngDepsIfaceAt MallocngCodeRodataCtx HeapStatePred Gib2IfacePred MallocngHeapPAt
  MallocngBlock callocAtom malloc_allzeropAtom malloc_replacedAtom malloc_size_classesAtom
  mallocNonOomSpec mallocAllzeropSpec malloc_allzerop_p_sym_ok_at
  mmapOpenHeapSepAt allocMetaStateSepAt mmapOpenHeapSepAt_to_heapPAt sepList
  calloc_v4_driver calloc_after_malloc_either_v4 abi1ToV4Spec abi1ToV4Spec_post_other
  fnSpecAt_abi1ToV4Spec memsetFlexV4Spec memsetFlexV4Spec_fnSpecAt mallocngHeapPAt_dup_tpidr)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rdlAllocSpec callocCustomSpec
  rust_alloc_zeroed_of_callocCustom_shim_ok rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement CliAllLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (abiCallOk_frame_conseq mallocngWithFrame)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (cliMuslAllocDepsGib2)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliCallocStack)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolNoMlKemLoaded LibsignalCliCoreNoMlKemNoMainLoaded
  cliStartupPlacement_of_full noMlKem_to_cliAll noMlKem_to_core)

/-! ## 1. Full-Range (`MAX_MALLOC_REQ`) Uninitialized `calloc` Contract -/

/-- Uninitialized full-range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`) `calloc(nmemb, sz)` contract. -/
@[expose] def callocUninitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec :=
  callocCustomSpec stackNeed
    (fun nmemb sz =>
      let total := nmemb * sz
      ⌜1 ≤ total ∧ total ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost total ≤ physAvail ∧ mallocSlotsCost total ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (fun nmemb sz ptr =>
      let total := nmemb * sz
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr total ∗ block ptr total ∗
      heap (physAvail - mallocPhysCost total) (slotsAvail - mallocSlotsCost total))

/-- Granularity-generic (`vg : VaGranularity`) full-range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`)
uninitialized `calloc` contract with strong `malloc_allzeropAtom`. -/
theorem calloc_uninit_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocUninitSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4928) := by
  rw [hplExt.sym_calloc]
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  let heapP := MallocngHeapPAt vg P γ pl
  let mAbi := mallocNonOomSpec heapP (MallocngBlock γ) physAvail slotsAvail 4880
  let mSpec := abi1ToV4Spec mAbi
  have hm_fn := fnSpecAt_abi1ToV4Spec (stackNeed := 4880) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hm_ok
  let azCalls : ProofLib.V4.V4CallSpec SepProp → Prop := fun spec =>
    ∃ (ptr : BitVec 64) (total : Nat),
      spec = abi1ToV4Spec (mallocAllzeropSpec heapP (MallocngBlock γ) ptr total
        (physAvail - mallocPhysCost total) (slotsAvail - mallocSlotsCost total))
  refine calloc_v4_driver hcode_calloc hpl.sym_malloc_replaced hplExt.ndef_allzerop
    hplExt.ven_calloc_malloc hplExt.ven_calloc_memset1 hplExt.ven_calloc_allzerop hplExt.ven_calloc_memset2
    (callocUninitSpec heapP (MallocngBlock γ) physAvail slotsAvail 4928)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [callocUninitSpec, callocCustomSpec, heapP]
      refine pure_sepConj_elim_left fun hp => ?_
      refine Entails.trans (mallocngHeapPAt_dup_tpidr vg P γ pl physAvail slotsAvail)
        (sepExists_mono fun tp => ?_)
      exact sepConj_mono_right _ (pure_sepConj_intro_left hp Entails.rfl))
    (fun rb rb1 rb2 hx => by dsimp only [callocUninitSpec, callocCustomSpec]; rw [hx]; exact Entails.rfl)
    mSpec hm_fn (fun t => abi1ToV4Spec_post_other mAbi [.int .w64 t])
    azCalls
    (fun spec ⟨ptr, total, hspec⟩ => by
      subst hspec
      exact fnSpecAt_abi1ToV4Spec (stackNeed := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (malloc_allzerop_p_sym_ok_at (vg := vg) (P := P) (γ := γ)
          hpl hplExt hcode_allzerop hsc_ro ptr total _ _))
    (fun spec => spec = memsetFlexV4Spec)
    (fun spec hspec => by subst hspec; exact memsetFlexV4Spec_fnSpecAt hmemset)
    (fun rb0 => by
      dsimp only [callocUninitSpec, callocCustomSpec, mSpec, abi1ToV4Spec, mAbi, mallocNonOomSpec]
      refine pure_sepConj_elim_left fun ⟨h1, hmax, hpc, hsc⟩ => ?_
      have hlt64 : rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmax (by decide)
      have htn : (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat = rb0.x0.toNat * rb0.x1.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      change _ ⊢ ⌜1 ≤ rb0.x0.toNat * rb0.x1.toNat ∧ rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64⌝ ∗
        (⌜1 ≤ (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)).toNat ∧ _⌝ ∗ _)
      rw [htn]
      exact pure_sepConj_intro_left ⟨h1, hlt64⟩
        (pure_sepConj_intro_left ⟨h1, hmax, hpc, hsc⟩ Entails.rfl))
    fun tp rb0 ab ptr h1 hlt64 => ?_
  let total := rb0.x0.toNat * rb0.x1.toNat
  let pa' := physAvail - mallocPhysCost total
  let sa' := slotsAvail - mallocSlotsCost total
  have htn : (BitVec.ofNat 64 total).toNat = total := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  dsimp only [mSpec, abi1ToV4Spec, mAbi, mallocNonOomSpec]
  rw [htn]
  refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ => ?_
  refine pure_sepConj_intro_left hptr_nz ?_
  conv => lhs; dsimp only [heapP]; unfold MallocngHeapPAt
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun stQ => sepExists_elim fun peQ =>
    sepExists_elim fun seQ => sepExists_elim fun retiredIdsQ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜VerifiedLibraries.Mallocng.Pure.MallocngStateInv stQ ∧
        4096 * stQ.metaAreas.length +
          (stQ.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
          pa' + peQ ≤ VerifiedLibraries.Mallocng.maxHeapPhysInit vg ∧
        P stQ pa' peQ sa' seQ⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hinvQ, hcapQ, hPQ⟩ => ?_
  let azAbi := mallocAllzeropSpec heapP (MallocngBlock γ) ptr total pa' sa'
  let azSpec := abi1ToV4Spec azAbi
  have hAzCall : azCalls azSpec := ⟨ptr, total, rfl⟩
  let R_mid : SepProp :=
    MallocngBlock γ ptr total ∗ AtomSep.ghostNatMapAuth γ stQ.allocTable ∗
    sepList (fun aid => AtomSep.ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
    VerifiedLibraries.Mallocng.mallocCtxSep (pl.atomAddr VerifiedLibraries.Mallocng.malloc_contextAtom.id) stQ ∗
    ptsToU32 (pl.atomAddr VerifiedLibraries.Mallocng.malloc_lockAtom.id) .full 0#32 ∗
    AtomSep.brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
    AtomSep.protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
    sepList (VerifiedLibraries.Mallocng.metaAreaSep stQ.secret) stQ.metaAreas ∗
    sepList (VerifiedLibraries.Mallocng.freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
    sepList (VerifiedLibraries.Mallocng.groupSepAt vg) stQ.groups ∗
    AtomSep.physMem (pa' + peQ) ∗ AtomSep.vaSlotsAt vg (sa' + seQ)
  let R_out : SepProp := MallocngBlock γ ptr total ∗ heapP pa' sa'
  refine Entails.trans
    (Q := ptsToUninit ptr total ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
    (by dsimp only [R_mid]; sep_perm) ?_
  refine calloc_after_malloc_either_v4
    (azSpec := azSpec) (F_az := emp) (R_out := R_out)
    rfl (Or.inr (Or.inl ⟨rfl, rfl, hAzCall⟩)) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    h1 hlt64 hptr_nz hptr_64
    (by
      rw [sepConj_emp]
      dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropSpec, R_mid, heapP]
      have hf := mmapOpenHeapSepAt_to_heapPAt (vg := vg) (Q := P) (γ := γ)
        (pl := pl) (retiredIds := retiredIdsQ) (sa := sa') (se := seQ) hinvQ hcapQ hPQ
      refine pure_sepConj_intro_left rfl
        (Entails.trans ?_ (sepConj_mono_right (MallocngBlock γ ptr total) hf))
      unfold mmapOpenHeapSepAt allocMetaStateSepAt; sep_frame)
    (fun rv => by
      rw [sepConj_emp]
      dsimp only [azSpec, abi1ToV4Spec, azAbi, mallocAllzeropSpec, R_out]
      exact Entails.rfl)
    (abi1ToV4Spec_post_other azAbi [.int .w64 ptr])
    (by
      rw [emp_sepConj]
      dsimp only [callocUninitSpec, callocCustomSpec, R_out, total, pa', sa']
      have hu : ptsTo ptr .full (List.replicate total 0#8) ⊢ |==> ptsToUninit ptr total := by
        simpa [List.length_replicate] using ptsTo_uninit_of_full ptr (List.replicate total 0#8)
      refine Entails.trans (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)) (bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ Entails.rfl)
    (by
      rw [emp_sepConj]
      dsimp only [callocUninitSpec, callocCustomSpec, R_out, total, pa', sa']
      refine Entails.trans ?_ (bupd_intro _)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ Entails.rfl)

/-! ## 2. Public `cli_rust_alloc_zeroed_uninit` Exports (Shared with `Cli.LinkExtProtocol`) -/

/-- `onExit`-polymorphic raw `.gib2` uninitialized `___rust_alloc_zeroed` contract over
`LibsignalCliCoreNoMlKemNoMainLoaded`. -/
theorem cli_rust_alloc_zeroed_uninit_core_raw_noMlKem_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hcore : ctx ⊢ LibsignalCliCoreNoMlKemNoMainLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcli : ctx ⊢ CliAllLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2RawOnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2RawOnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) := by
  intro m pa sa
  have hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hcore (by dsimp only [LibsignalCliCoreNoMlKemNoMainLoaded]; sep_frame)
  have hext : ctx ⊢ MallocngExtCodeCtx pl :=
    Entails.trans hcli (by dsimp only [CliAllLoadedCtx]; sep_frame)
  have hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
    fun rb cap hsp hcap => Reaches.mono_pre
      (sepConj_mono (Entails.trans hcli (by dsimp only [CliAllLoadedCtx]; sep_frame)) Entails.rfl)
      (memset_uninit_sym_ok hfull.extra.sym_memset rb cap hsp hcap)
  have hm_malloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) pa sa 4880) :=
    fun rb cap hsp hcap => Reaches.mono_pre (sepConj_mono hm Entails.rfl) (m.malloc_ok pa sa rb cap hsp hcap)
  refine rust_alloc_zeroed_of_callocCustom_shim_ok
    hfull.runtime.sym_rust_alloc_zeroed hfull.runtime.sym_rdl_alloc_zeroed
    (Entails.trans hrt_ctx (by dsimp only [RuntimeLoadedCtx]; sep_frame))
    (Entails.trans hrt_ctx (by dsimp only [RuntimeLoadedCtx]; sep_frame))
    (by decide) (by decide) (by decide)
    hfull.runtime.ven_rust_alloc_zeroed hfull.runtime.ven_rdl_alloc_zeroed
    (by decide : Nat.max 48 4928 ≤ cliCallocStack)
    (fun _ => by
      dsimp only [rdlAllocSpec]; rw [Nat.mul_one]
      exact pure_sepConj_elim_left fun ⟨h1, hmax, hal16, halreq, hpc, hsc⟩ =>
        pure_sepConj_intro_left ⟨hal16, halreq⟩ (pure_sepConj_intro_left ⟨h1, hmax, hpc, hsc⟩ Entails.rfl))
    (fun _ _ => by dsimp only [rdlAllocSpec]; rw [Nat.mul_one]; exact Entails.rfl)
    (calloc_uninit_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (γ := γ)
      hfull.mallocng hfull.cliAll.mallocngExt
      (MallocngDepsIfaceAt.ofMuslAllocDeps (cliMuslAllocDepsGib2 onExit hfull.cliAll hfull.extra.sym_errno))
      hm (Entails.trans hext (by dsimp only [MallocngExtCodeCtx]; sep_frame))
      (Entails.trans hext (by dsimp only [MallocngExtCodeCtx]; sep_frame)) hmemset pa sa hm_malloc)

/-- `onExit`-polymorphic uninitialized `___rust_alloc_zeroed` contract over
`LibsignalCliCoreNoMlKemNoMainLoaded` + `CliAllLoadedCtx` + `m.Ctx`. -/
theorem cli_rust_alloc_zeroed_uninit_core_noMlKem_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hcore : ctx ⊢ LibsignalCliCoreNoMlKemNoMainLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hcli : ctx ⊢ CliAllLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) := fun pa sa =>
  abiCallOk_frame_conseq (cliShaHwStorageInv pl)
    (cli_rust_alloc_zeroed_uninit_core_raw_noMlKem_ok hfull i sp0 γ hcore hcli hm pa sa) (Nat.le_refl _)
    (fun _ => by dsimp only [rdlAllocSpec, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
    (fun _ _ => by dsimp only [rdlAllocSpec, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)

/-- `onExit`-polymorphic wrapper for `cli_rust_alloc_zeroed_uninit_core_noMlKem_ok` from
`CliNonProtocolNoMlKemLoaded`. -/
theorem cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa cliCallocStack) :=
  cli_rust_alloc_zeroed_uninit_core_noMlKem_ok hfull i sp0 γ (noMlKem_to_core hstat) (noMlKem_to_cliAll hstat) hm

end LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit
