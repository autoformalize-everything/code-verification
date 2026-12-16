/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanics3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs

/-!
# Location-Aware SPQR `spqr::recv` Panic Assembly (`Cli.LinkSpqrPanics`)

Top-level barrel and pooled `.gib2` `AbiCallOk` / `Reaches` divergence contracts for `spqrRecvSym`
(`spqr::recv`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics

export LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (
  CliSpqrPanicPlacement CliSpqrPanicRoCtx ck_next_chain_key_panic_loc_ok
  chain_send_key_panic_loc_ok chain_send_key_panic_loc_of_chainOk)
export LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool (recvKey_panic_cases_of_chainOk)
export LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 (
  statesWf_of_bok statesRootKeyMaxOk_of_bok states_recv_panic_cases_of_bok
  ek_sent_ct1_recv_ct2_panic_loc_ok states_recv_panic_ct1AckByte_loc_ok)
export LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 (
  TopRecvPanicCase topStateTight_recv_panic_cases chainRecvKeyPanicBudgetSpec
  chainRecvKeyPanicBudgetSpec_frameX16 chainRecvKeyPanicBudgetSpec_frameX30)
export LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 (
  spqrRecvPanicBranchCost spqrRecvPanicStackNeed spqrRecvPanicSpec
  spqrRecvPanicSpec_frameX16 spqrRecvPanicSpec_frameX30)
export LibsignalBinary.Proofs.Cli.LinkSpqrPanics3 (spqr_recv_panic_of_deps_ok)

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent SepProp StackBelow
  ptsToUninit regsOwn sepConj_mono sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memsetSpec memmoveSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Chain Epoch Message MlKem States recv spqrAuthApi
  spqrDeps spqrHkdfWith spqrPolyApi)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk)
open CryptoVerification.SpqrV1Sync.SendTotal (RecvSmallTight)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK PANIC_HOOK_HEAP_PHYS
  PANIC_HOOK_HEAP_SLOTS optionExpectLocSpec CliPanicLocContracts)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Spqr.Defs (spqrRecvSym extMemsetSym SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (SpqrRecvPlacement SpqrRecvCodeCtx)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 (ekSentCt1PhysNeed ekSentCt1SlotsNeed)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (SpqrTopApiPlacement SpqrTopApiCodeCtx)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx SpqrExtRoCtx
  spqrLoaded_to_recvCodeCtx spqrLoaded_to_kdfAuthCodeCtx)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS SpqrPoolEnv enter_spqrSharedPool
  exit_spqrSharedPool)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (abiCallOk_frame_conseq
  mSharedSha mSharedSha_heap mSharedOnce mSharedOnce_heap mSharedOnce_block
  hkdf_to_slice_sha_chain_ok SpqrPooledSiblingDeps SpqrPoolExtDeps)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (chain_code_of_full memcpy_ctx_ok
  mkSpqrRecvDepsOnce mkSpqrTopApiDepsOnce)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 (statesRecvPanicStackNeed)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool (chainRecvKeyPanicPoolSN
  chainRecvKeyPanicPoolSpec chain_recv_key_panic_sharedOnce_ok)

/-! ## 1. Dependency-Parameterized Location-Aware `spqr::recv` Panic Entrypoints -/

/-- Concrete `CliPanicLocContracts` instantiation of `spqr_recv_panic_of_deps_ok` parameterized by
`(chainPanicPhys chainPanicSlots chainPanicSN : Nat)` so `LinkExtSpqr` can supply the shared-pool
`Chain::recv_key` panic contract (`12,000,000` B / `1,620` slots on `mSharedOnce`). -/
theorem spqr_recv_panic_loc_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (rdeps : SpqrRecvDeps F K onExit pl ctx m)
    (chainPanicPhys chainPanicSlots chainPanicSN : Nat) (abortPre : SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat)
    (hpl_top : SpqrTopApiPlacement pl) (hpl_recv : SpqrRecvPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hcode_top : ctx ⊢ SpqrTopApiCodeCtx pl) (hcode_recv : ctx ⊢ SpqrRecvCodeCtx pl)
    (hro_spqr : ctx ⊢ CliSpqrPanicRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre)
    (hchain_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa chainPanicPhys chainPanicSlots chainPanicSN))
    (hstack : spqrRecvPanicStackNeed d (statesRecvPanicStackNeed rdeps) chainPanicSN ≤ stackNeed) :
    let stPanP := fun (st : States spqrPolyApi (spqrAuthApi F)) (_ : Message spqrPolyApi) =>
      match st with | .ekSentCt1Received s => ekSentCt1PhysNeed rdeps s | _ => 0
    let stPanS := fun (st : States spqrPolyApi (spqrAuthApi F)) (_ : Message spqrPolyApi) =>
      match st with | .ekSentCt1Received s => ekSentCt1SlotsNeed rdeps s | _ => 0
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs abortPre
        physAvail slotsAvail
        (spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
          stPanP d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
          (fun _ _ _ => chainPanicPhys) stateBs msgBs)
        (spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
          stPanS d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
          (fun _ _ _ => chainPanicSlots) stateBs msgBs)
        stackNeed) := by
  refine spqr_recv_panic_of_deps_ok F K m d _ _ (fun _ _ _ => chainPanicPhys) (fun _ _ _ => chainPanicSlots)
    (statesRecvPanicStackNeed rdeps) chainPanicSN
    abortPre stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs physAvail slotsAvail stackNeed
    hpl_top hcode_top ?_ (fun sretP selfP ch ep idx pa sa hok hsm => hchain_panic sretP selfP ch ep idx pa sa hok hsm) hstack
  intro outP selfP msgP dqM st msg pa sa _ _
  exact states_recv_panic_ct1AckByte_loc_ok rdeps outP selfP msgP dqM st msg abortPre pa sa _ _
    (statesRecvPanicStackNeed rdeps) hcode_recv hpl_recv hpl_spqr hro_spqr hlog hp
    (fun s hs => by subst hs; exact Nat.le_refl _) (fun s hs => by subst hs; exact Nat.le_refl _) (Nat.le_refl _)

/-! ## 2. Pooled `.gib2` `spqr::recv` Panic Entrypoints (`64 MiB` / `16,384` Slots) -/

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx]
    (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (by sep_frame : ctx ⊢ ctx ∗ ctx) (sepConj_mono ha hb)

private theorem pull4 {A B C D E : SepProp} : A ∗ B ∗ C ∗ (D ∗ E) ⊢ D ∗ (A ∗ B ∗ C ∗ E) := by sep_perm

/-- Lifts `CliPanicLocContracts` from `(fun pa sa => env.mGib2.Heap pa sa ∗ shaInv)` to
`(mSharedOnce env shaInv ...).Heap` via `exit_spqrSharedPool` and `SpqrOnceStorageInv` framing. -/
theorem cliPanicLocContracts_mSharedOnce_of_mGib2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat) (abortPre : SepProp)
    (hp : CliPanicLocContracts onExit pl ctx (fun pa sa => env.mGib2.Heap pa sa ∗ shaInv) abortPre) :
    CliPanicLocContracts onExit pl ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor).Heap abortPre :=
  { panic_const_add_loc_ok := hp.panic_const_add_loc_ok
    panic_const_sub_loc_ok := hp.panic_const_sub_loc_ok
    option_expect_loc_ok := fun stackNeed msgPtr msgLen locPtr pa0 sa0 =>
      abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
        (hp.option_expect_loc_ok stackNeed msgPtr msgLen locPtr (paFloor + pa0) (saFloor + sa0))
        (Nat.le_refl _)
        (fun rb => by
          dsimp only [optionExpectLocSpec, mSharedOnce_heap, mSharedSha_heap]
          have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
          rw [← env.mGib2_heap] at hexit; sep_rw [hexit]
          have hup : (⌜rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msgLen ∧ rb.x2 = locPtr ∧
              PANIC_HOOK_STACK ≤ stackNeed ∧ PANIC_HOOK_HEAP_PHYS ≤ pa0 ∧ PANIC_HOOK_HEAP_SLOTS ≤ sa0⌝ ∗ abortPre) ⊢
              (⌜rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msgLen ∧ rb.x2 = locPtr ∧
                PANIC_HOOK_STACK ≤ stackNeed ∧ PANIC_HOOK_HEAP_PHYS ≤ paFloor + pa0 ∧
                PANIC_HOOK_HEAP_SLOTS ≤ saFloor + sa0⌝ ∗ abortPre) :=
            pure_sepConj_elim_left fun ⟨h0, h1, h2, hstk, hp0, hs0⟩ =>
              pure_sepConj_intro_left ⟨h0, h1, h2, hstk, by omega, by omega⟩ Entails.rfl
          sep_rw [hup]; sep_perm)
        (fun _ _ => by dsimp only [optionExpectLocSpec]; exact AtomSep.sepConj_elim_left _ _) }

/-- Pooled `.gib2` `spqr::recv` panic contract (`64 MiB` / `16,384` slots) entering `mSharedOnce`
and discharging both `States::recv` and `Chain::recv_key` (`12,000,000` B / `1,620` slots) panics. -/
theorem spqr_recv_panic_sharedOnce_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ) (hpl : SpqrFullPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hro_spqr : ctx ⊢ CliSpqrPanicRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (abortPre : SepProp)
    (hp : CliPanicLocContracts onExit pl ctx (fun pa sa => env.mGib2.Heap pa sa ∗ shaInv) abortPre)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hbudget : ∀ gid0 ma0 m0 paFloor saFloor : Nat,
      let d := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
      let rdeps := mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor
      let stPanP := fun (st : States spqrPolyApi (spqrAuthApi F)) (_ : Message spqrPolyApi) =>
        match st with | .ekSentCt1Received s => ekSentCt1PhysNeed rdeps s | _ => 0
      let stPanS := fun (st : States spqrPolyApi (spqrAuthApi F)) (_ : Message spqrPolyApi) =>
        match st with | .ekSentCt1Received s => ekSentCt1SlotsNeed rdeps s | _ => 0
      TopStateTight F K stateBs → msgBs.length < 2 ^ 61 →
      (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic = true →
      spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
        stPanP d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
        (fun _ _ _ => CHAIN_RECV_KEY_POOL_PHYS) stateBs msgBs ≤ SPQR_SHARED_MARGINAL_PHYS ∧
      spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
        stPanS d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
        (fun _ _ _ => CHAIN_RECV_KEY_POOL_SLOTS) stateBs msgBs ≤ SPQR_SHARED_MARGINAL_SLOTS ∧
      spqrRecvPanicStackNeed d (statesRecvPanicStackNeed rdeps)
        (chainRecvKeyPanicPoolSN (1232 + ext.compressSN)) ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec F K (fun pa0 sa0 => env.mGib2.Heap pa0 sa0 ∗ shaInv) env.mGib2.Block
        stateVecPtr msgVecPtr sretPtr dqSt dqMsg
        stateBs msgBs (SpqrOnceStorageInv pl ∗ abortPre)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) := by
  intro rb stackCap hsp hstk_cap; dsimp only [spqrRecvPanicSpec]
  refine Reaches.mono_pre pull4
    (Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_b, hmsg_nz, hmsg_al, hmsg_b,
      hsr_nz, hsr_al, hsr_b, htight, hmsg_lt, hpan, hpa, hsa⟩ => ?_)
  let paFloor := pa - SPQR_RECV_POOL_PHYS; let saFloor := sa - SPQR_RECV_POOL_SLOTS
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := paFloor) (saFloor := saFloor) (pa := SPQR_SHARED_MARGINAL_PHYS) (sa := SPQR_SHARED_MARGINAL_SLOTS)
    (by dsimp only [paFloor, DESER_WARMUP_PHYS, SPQR_RECV_POOL_PHYS, SPQR_SHARED_MARGINAL_PHYS] at *; omega)
    (by dsimp only [saFloor, SPQR_RECV_POOL_SLOTS, SPQR_SHARED_MARGINAL_SLOTS] at *; omega)
  rw [← env.mGib2_heap] at henter; sep_rw [henter]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun gid0 => Reaches.exists_left fun ma0 => Reaches.exists_left fun m0 => ?_
  let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let d := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
  let rdeps := mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor
  obtain ⟨hp_b, hs_b, hstk_b⟩ := hbudget gid0 ma0 m0 paFloor saFloor htight hmsg_lt hpan
  have hchain_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa0 sa0,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa0 sa0 CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS
          (chainRecvKeyPanicPoolSN (1232 + ext.compressSN))) := by
    intro _ _ _ _ _ sretP selfP ch ep idx pa0 sa0 hok hsm rbC stackCapC hspC hstkC
    have hpool := chain_recv_key_panic_sharedOnce_ok F shaInv env gid0 ma0 m0 paFloor saFloor
      sretP selfP ch ep idx abortPre pa0 sa0 (1232 + ext.compressSN)
      (chainRecvKeyPanicPoolSN (1232 + ext.compressSN)) hok hsm (Nat.le_refl _)
      hpl.chain hpl_spqr (chain_code_of_full hctx) ((dup_ctx hctx hro).trans (by extract_loaded_ctx))
      hro_spqr ((dup_ctx hctx hro).trans (by extract_loaded_ctx))
      hpl.kdfAuth.ven_cat_shim hpl.kdfAuth.ven_cat_alloc hpl.kdfAuth.ven_cat_mc0 hpl.kdfAuth.ven_cat_mc1
      (hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + ext.compressSN) shaInv (Nat.le_refl _)
        hpl.kdfAuth (spqrLoaded_to_kdfAuthCodeCtx hctx hro) (memcpy_ctx_ok env) hmemset ext.compress_ok)
      hp rbC stackCapC hspC hstkC
    refine Reaches.mono_pre ?_ hpool
    dsimp only [chainRecvKeyPanicBudgetSpec, chainRecvKeyPanicPoolSpec]; rw [mSharedOnce_block]
    have hc_up : (⌜rbC.x0 = sretP ∧ rbC.x1 = selfP ∧ rbC.x2 = ep ∧ rbC.x3.truncate 32 = idx ∧
        sretP ≠ 0#64 ∧ sretP.toNat % 8 = 0 ∧ sretP.toNat + 0x20 ≤ 2 ^ 64 ∧
        selfP ≠ 0#64 ∧ selfP.toNat % 8 = 0 ∧ selfP.toNat + 0x58 ≤ 2 ^ 64 ∧
        (ch.recvKey (spqrHkdfWith F) ep idx).isPanic = true ∧
        CHAIN_RECV_KEY_POOL_PHYS ≤ pa0 ∧ CHAIN_RECV_KEY_POOL_SLOTS ≤ sa0⌝ ∗ abortPre) ⊢
        (⌜rbC.x0 = sretP ∧ rbC.x1 = selfP ∧ rbC.x2 = ep ∧ rbC.x3.truncate 32 = idx ∧
          sretP.toNat + 0x20 ≤ 2 ^ 64 ∧ (ch.recvKey (spqrHkdfWith F) ep idx).isPanic = true ∧
          CHAIN_RECV_KEY_POOL_PHYS ≤ pa0 ∧ CHAIN_RECV_KEY_POOL_SLOTS ≤ sa0⌝ ∗ abortPre) :=
      pure_sepConj_elim_left fun ⟨c0, c1, c2, c3, _, _, csb, _, _, _, cpan, cpa, csa⟩ =>
        pure_sepConj_intro_left ⟨c0, c1, c2, c3, csb, cpan, cpa, csa⟩ Entails.rfl
    sep_rw [hc_up]; sep_perm
  have hcall_once := spqr_recv_panic_loc_ok F K m d rdeps
    CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS (chainRecvKeyPanicPoolSN (1232 + ext.compressSN))
    abortPre stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS stackNeed
    hpl.topApi hpl.recv hpl_spqr ((dup_ctx hctx hro).trans (by extract_loaded_ctx))
    (spqrLoaded_to_recvCodeCtx hctx hro) hro_spqr hlog
    (cliPanicLocContracts_mSharedOnce_of_mGib2 env gid0 ma0 m0 paFloor saFloor abortPre hp)
    hchain_panic hstk_b rb stackCap hsp hstk_cap
  refine Reaches.mono_pre ?_ (Reaches.mono_post
    (fun _ => by dsimp only [spqrRecvPanicSpec]; simp only [sepExists_sepConj_right]; exact Entails.rfl) hcall_once)
  dsimp only [spqrRecvPanicSpec, m]; rw [env.mGib2_block, mSharedOnce_block, mSharedOnce_heap]
  refine (by sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackCap ∗ _).trans
    (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_b, hmsg_nz, hmsg_al, hmsg_b,
        hsr_nz, hsr_al, hsr_b, htight, hmsg_lt, hpan, hp_b, hs_b⟩ (by sep_perm)))))

/-- Direct pooled `.gib2` `Reaches` form of `spqr::recv` divergence consuming the single
`SpqrOnceStorageInv pl` inside `(SpqrOnceStorageInv pl ∗ abortPre)`, matching
`CliExtStoresSpqr.spqr_recv_panic` in 1 line. -/
theorem spqr_recv_panic_pool_reaches (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb : MachineRegs)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (abortPre : SepProp) (pa sa pn sln sn cap : Nat)
    (hcall : AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec F K m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
        (SpqrOnceStorageInv pl ∗ abortPre) pa sa pn sln sn))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : sn ≤ cap)
    (hx0 : rb.x0 = stPtr) (hx1 : rb.x1 = msgPtr) (hx8 : rb.x8 = sretPtr)
    (hst_nz : stPtr ≠ 0#64) (hst_al : stPtr.toNat % 8 = 0) (hst_bnd : stPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg_nz : msgPtr ≠ 0#64) (hmsg_al : msgPtr.toNat % 8 = 0) (hmsg_bnd : msgPtr.toNat + 24 ≤ 2 ^ 64)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (htight : TopStateTight F K stBs) (hmsg_lt : msgBs.length < 2 ^ 61)
    (hpan : (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true)
    (hpa : pn ≤ pa) (hsa : sln ≤ sa) :
    Reaches onExit (pl.symAddr spqrRecvSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
        SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre)
      (fun _ => ⌜False⌝) := by
  refine Reaches.conseq ?_ (fun _ => ?_) (hcall rb cap hsp hcap)
  · dsimp only [spqrRecvPanicSpec, RustVecU8Own, SpqrByteVecOwn]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (pure_sepConj_intro_left
        ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_bnd, hmsg_nz, hmsg_al, hmsg_bnd,
         hsret_nz, hsret_al, hsret_bnd, htight, hmsg_lt, hpan, hpa, hsa⟩ Entails.rfl))))
    sep_perm
  · dsimp only [spqrRecvPanicSpec]
    exact pure_sepConj_elim_left fun _ => sepExists_elim fun _ => pure_sepConj_elim_left fun _ => by sep_frame

end LibsignalBinary.Proofs.Cli.LinkSpqrPanics
