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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallDeserPool3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Stage B Pool, Sub-Atoms, & Clone Helpers (`Cli.HandshakeDecryptPrekey2a`)

Provides `HandshakeSmallPool`, sub-atom windows (`0x16b4`, `0x1858`, `0x189c`), spatial layout
peeks, and cloned `Option<PendingPreKey>` / `Option<PendingKyberPreKey>` packers in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (GName Dfrac SepProp SepPersistent Entails MachineRegs AbiCallOk Reaches emp ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepImp_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtom)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSpec)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open LibsignalBinary.Generated.Cli (
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own RustBoxSliceOwn
  PublicKeyAt OptBoxSliceOwn ProtoChainData ProtoChainOwn VecProtoChainOwn ProtoPendingPreKeyData
  OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn
  SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame abiCallOk_frame_conseq)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  preKeyStoreVtAtom signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom handshakeChainCloneAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_forget_ptsTo ClonedVecParts
  clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec)
open LibsignalBinary.Proofs.Cli.SmallClonePool (SmallClonePoolHeap smallClonePoolHeap_mono
  enter_smallClonePool exit_smallClonePool rust_alloc_std_small_pool_in_runtime_ctx handshake_chain_clone_small_pool_ok)
open LibsignalBinary.Proofs.Cli.SmallDeserPool3 (DESER_POOL_WARMUP_PHYS DESER_POOL_WARMUP_SLOTS
  enter_deserPoolHeap exit_deserPoolHeap mkDeserPoolIface mkDeserPoolIface_ctx_eq
  mkDeserPoolIface_reallocStackNeed
  rdlAllocSmall64Spec rust_alloc_small64_deserPool_ok protocolExtWire_reheap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs reaches_pers_extract sepImp_mp_swap
  split_ptsTo_word32 ptsToU32_pair_u64 zext32_or_shift32_lo zext32_or_shift32_hi HasCtx StripMdpSub exit_mdpSub)

/-! ## 1. Session-Wide Small-Allocation Pool Interface (`HandshakeSmallPool`) & Sub-Atom Windows -/

structure HandshakeSmallPoolFor (PoolHeap : Nat → Nat → SepProp)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  mono : ∀ {pa' pa0 sa' sa0}, pa' ≤ pa0 → sa' ≤ sa0 → PoolHeap pa0 sa0 ⊢ PoolHeap pa' sa'
  enter : ∀ pa sa, m.Heap (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢ PoolHeap pa sa
  exit : ∀ pa sa, PoolHeap pa sa ⊢ m.Heap pa sa
  alloc_std_ok : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec PoolHeap m.Block pa sa m.mallocStackNeed)
  chain_clone_ok : ∀ srcBlock sretPtr srcPtr dq ch pa sa, AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
    (amortizedProtoChainCloneSpec PoolHeap m.Block srcBlock sretPtr srcPtr dq ch pa sa m.mallocStackNeed)
  deser_pool :
    ∃ DeserIface : Nat → MallocngIface onExit pl,
      (∀ gid0, (DeserIface gid0).Block = m.Block) ∧
      (∀ gid0, ctx ⊢ (DeserIface gid0).Ctx) ∧
      (∀ gid0, (DeserIface gid0).mallocStackNeed = m.mallocStackNeed) ∧
      (∀ gid0, (DeserIface gid0).reallocStackNeed = m.reallocStackNeed) ∧
      (∀ gid0, (DeserIface gid0).freeStackNeed = m.freeStackNeed) ∧
      (∀ gid0, 64 ≤ (DeserIface gid0).reallocStackNeed) ∧
      (∀ pa sa, m.Heap (DESER_POOL_WARMUP_PHYS + pa) (DESER_POOL_WARMUP_SLOTS + sa) ⊢
        ∃ₛ gid0, (DeserIface gid0).Heap pa sa) ∧
      (∀ gid0 pa sa, (DeserIface gid0).Heap pa sa ⊢ m.Heap pa sa) ∧
      (∀ gid0, ProtocolExtWire onExit pl ctx m → ProtocolExtWire onExit pl ctx (DeserIface gid0)) ∧
      (∀ gid0 pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSmall64Spec (DeserIface gid0).Heap (DeserIface gid0).Block pa sa
          (DeserIface gid0).mallocStackNeed))

@[expose] def HandshakeSmallPool (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∃ PoolHeap : Nat → Nat → SepProp, HandshakeSmallPoolFor PoolHeap onExit pl ctx m

theorem handshakeSmallPool_of_mkMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (hpl : CliHrmPlacement pl) (hwireMod : WireSatisfiesModule pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    HandshakeSmallPool onExit pl ctx (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) :=
  ⟨SmallClonePoolHeap γ pl,
   { mono := smallClonePoolHeap_mono, enter := enter_smallClonePool γ pl, exit := exit_smallClonePool γ pl
     alloc_std_ok := fun pa sa => rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl.runtime hrt hm pa sa
     chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
       handshake_chain_clone_small_pool_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ srcBlock sretPtr srcPtr dq ch pa sa hpl hctx hrt hm
     deser_pool := ⟨mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ,
       fun _ => rfl,
       fun gid0 => by rw [mkDeserPoolIface_ctx_eq]; exact hm,
       fun _ => rfl, fun _ => rfl, fun _ => rfl,
       fun _ => by simp,
       fun pa sa => enter_deserPoolHeap γ pl (Nat.le_refl _) (Nat.le_refl _),
       fun gid0 pa sa => exit_deserPoolHeap γ pl gid0 pa sa,
       fun gid0 hw => protocolExtWire_reheap hw hwireMod hwireCtx hpl.runtime hrt
         (by rw [mkDeserPoolIface_ctx_eq]; exact hm) (by simp),
       fun gid0 pa sa => rust_alloc_small64_deserPool_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl.runtime hrt hm gid0 pa sa⟩ }⟩

theorem handshakeSmallPool_withFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hp : HandshakeSmallPool onExit pl ctx m) (R : SepProp)
    (hpl : CliHrmPlacement pl) (hwireMod : WireSatisfiesModule pl)
    (hwireCtx : ctx ⊢ WireLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    HandshakeSmallPool onExit pl ctx (mallocngWithFrame m R) := by
  rcases hp with ⟨PoolHeap, hpFor⟩
  rcases hpFor.deser_pool with
    ⟨DeserIface, hblk, hctx_d, hmsn, hrsn, hfsn, h64, henter_d, hexit_d, _, halloc64⟩
  refine ⟨fun pa sa => PoolHeap pa sa ∗ R,
    { mono := fun hp' hs' => sepConj_mono_left R (hpFor.mono hp' hs')
      enter := fun pa sa => sepConj_mono_left R (hpFor.enter pa sa)
      exit := fun pa sa => sepConj_mono_left R (hpFor.exit pa sa)
      alloc_std_ok := fun pa sa =>
        abiCallOk_frame_conseq R (hpFor.alloc_std_ok pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
        abiCallOk_frame_conseq R (hpFor.chain_clone_ok srcBlock sretPtr srcPtr dq ch pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by dsimp only [amortizedProtoChainCloneSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by dsimp only [amortizedProtoChainCloneSpec, mallocngWithFrame]; sep_perm))
      deser_pool := ⟨fun gid0 => mallocngWithFrame (DeserIface gid0) R,
        fun gid0 => hblk gid0,
        fun gid0 => hctx_d gid0,
        fun gid0 => hmsn gid0,
        fun gid0 => hrsn gid0,
        fun gid0 => hfsn gid0,
        fun gid0 => h64 gid0,
        fun pa sa => by
          dsimp only [mallocngWithFrame]
          refine Entails.trans (sepConj_mono_left R (henter_d pa sa)) ?_
          rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl,
        fun gid0 pa sa => sepConj_mono_left R (hexit_d gid0 pa sa),
        fun gid0 hw => protocolExtWire_reheap hw hwireMod hwireCtx hpl.runtime hrt (hctx_d gid0) (h64 gid0),
        fun gid0 pa sa =>
          abiCallOk_frame_conseq R (halloc64 gid0 pa sa) (Nat.le_refl _)
            (fun _ => Entails.of_eq (by dsimp only [rdlAllocSmall64Spec, mallocngWithFrame]; sep_perm))
            (fun _ _ => Entails.of_eq (by dsimp only [rdlAllocSmall64Spec, mallocngWithFrame]; sep_perm))⟩ }⟩

@[expose] def mdpWin16b4Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x16b4 }, align := 4
    bytes := [0x5280006a#32, 0x91096268#32, 0x910a626b#32, 0x390ef3ea#32, 0xa947266a#32, 0x3dc00100#32, 0xb9401108#32, 0xaa1903f4#32, 0xf901efff#32, 0xf901dbe9#32, 0x910ef3e9#32, 0x3d800160#32, 0xaa1303eb#32, 0xb902aa68#32, 0x910ec3e8#32, 0xf901e3e9#32, 0xf9404269#32, 0xf901ebe8#32, 0xf84f8d68#32, 0xf901e7ea#32, 0xf90057ea#32, 0x3941c14a#32, 0xb100051f#32, 0xf90047e9#32, 0x52800109#32, 0xd1006168#32, 0xb900bbea#32, 0xf901f3e9#32, 0xa905efeb#32, 0xf90037e8#32, 0xf901f7ff#32, 0xf90063fc#32, 0x540037a0#32, 0xf9408678#32, 0xb9424276#32, 0xb900d3f6#32, 0xb4000ad8#32, 0xf9408275#32, 0x94000000#32, 0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb400fec0#32, 0xaa1503e1#32, 0xaa1803e2#32, 0xaa0003f9#32, 0x94000000#32, 0x1400004c#32, 0xad528660#32, 0x912a83e9#32, 0x3dc09e62#32, 0x90000008#32, 0x910883fb#32, 0xaa1903f4#32, 0xad000520#32, 0x3d800922#32, 0xf9400108#32, 0xb4000608#32].flatMap leBytes32
    relocs := [
      { offset := 0x98, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xa4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xb8, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xcc, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xe0, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }] }

set_option maxRecDepth 200000 in
theorem mdpWin16b4Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin16b4Atom 0x16b4 = true := by decide

@[expose] def mdpWin1858Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x1858 }, align := 4
    bytes := [0x3cc0c120#32, 0x3cc1c121#32, 0xb94acfe8#32, 0xb94aabf6#32, 0xf94553f7#32, 0xad000740#32, 0xb903a3e8#32, 0x14000739#32].flatMap leBytes32
    relocs := [] }

set_option maxRecDepth 200000 in
theorem mdpWin1858Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1858Atom 0x1858 = true := by decide

@[expose] def mdpWin189cAtom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x189c }, align := 4
    bytes := [0x52800039#32, 0xf9409277#32, 0x910883fb#32, 0x912503f6#32, 0xb4000197#32, 0xf9408e75#32, 0x94000000#32, 0xaa1703e0#32, 0x52800021#32, 0x94000000#32, 0xb400f320#32, 0xaa1503e1#32, 0xaa1703e2#32, 0xf9004be0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32, 0xf9004be8#32, 0xf90067f7#32, 0xf9409e77#32, 0xb4000197#32, 0xf9409a75#32, 0x94000000#32, 0xaa1703e0#32, 0x52800021#32, 0x94000000#32, 0xb400f120#32, 0xaa1503e1#32, 0xaa1703e2#32, 0xf9001fe0#32, 0x94000000#32, 0x14000003#32, 0x52800028#32, 0xf9001fe8#32, 0xf940c668#32, 0xb9424669#32, 0xb100051f#32, 0xb90047e9#32, 0x54000200#32, 0x910fc3e0#32, 0x91062261#32, 0x94000000#32, 0x3cc98340#32, 0x3cca8341#32, 0x3ccb8342#32, 0xf941fbe8#32, 0xad0106c0#32, 0x3ccc8340#32, 0x3cc78341#32, 0xf9001be8#32, 0xad0202c2#32, 0x3cc88340#32, 0xad0002c1#32, 0x14000002#32, 0xf9001be8#32, 0xf940aa7c#32, 0xa904e7f7#32, 0xf9003bf8#32, 0xb40004bc#32, 0x52800d08#32, 0xf940a678#32, 0x9b087f95#32, 0x94000000#32, 0xaa1503e0#32, 0x52800101#32, 0x94000000#32, 0xb400ed40#32, 0x52800d08#32, 0xaa0003f9#32, 0xaa1f03f5#32, 0x9b087f96#32, 0xaa1c03f7#32, 0xaa1803e1#32, 0xeb1502df#32, 0x540002c0#32, 0x910fc3e0#32, 0xd10006f7#32, 0x9101a038#32, 0x8b15033a#32, 0x94000000#32, 0x910e03e8#32, 0x9101a2b5#32, 0xaa1803e1#32, 0xad450500#32, 0x3dc03102#32, 0x3d801742#32, 0xad018740#32, 0xad440d01#32, 0x3dc01d00#32, 0xf9422be8#32, 0xad000740#32, 0xf9003348#32, 0x3d800b43#32, 0xb5fffd97#32, 0x14000002#32, 0x52800119#32, 0xf940fa68#32, 0xb100051f#32, 0x54000260#32, 0xb9420a69#32, 0xb9420e68#32, 0xf941027a#32, 0x290423e9#32, 0xb9421a68#32, 0xb9001fe8#32, 0xb40001da#32, 0xf940fe75#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400e740#32, 0xaa1503e1#32, 0xaa1a03e2#32, 0xf9000be0#32, 0x94000000#32, 0x14000005#32, 0x9280001a#32, 0x14000005#32, 0x52800028#32, 0xf9000be8#32, 0xf9410a68#32, 0xf90007e8#32, 0xf9411268#32, 0xb100051f#32, 0x54000200#32, 0xf9411a76#32, 0xb9423a68#32, 0xb9001be8#32, 0xb40001d6#32, 0xf9411675#32, 0x94000000#32, 0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb400e500#32, 0xaa1503e1#32, 0xaa1603e2#32, 0xf90003e0#32, 0x94000000#32, 0x14000005#32, 0x92800016#32, 0x14000003#32, 0x52800028#32, 0xf90003e8#32, 0xf940b678#32, 0xfd412668#32, 0xf90017fc#32, 0xb40001b8#32, 0xf940b275#32, 0x94000000#32, 0xaa1803e0#32, 0x52800021#32, 0x94000000#32, 0xb400e180#32, 0xaa1503e1#32, 0xaa1803e2#32, 0xaa0003f7#32, 0xaa1a03fc#32, 0x94000000#32, 0x14000003#32, 0xaa1a03fc#32, 0x52800037#32, 0xf940c27a#32, 0xb40001ba#32, 0xf940be7b#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32, 0xb400dfe0#32, 0xaa1b03e1#32, 0xaa1a03e2#32, 0xaa0003f5#32, 0x94000000#32, 0x910883fb#32, 0x14000002#32, 0x52800035#32, 0x912503e9#32, 0x912a83e8#32, 0xf9057bf9#32, 0xad410520#32, 0xf90583f8#32, 0xf90587f7#32, 0xf9058bf8#32, 0x3c8b8100#32, 0x3c8c8101#32, 0xad420520#32, 0xf9058ffa#32, 0xf90593f5#32, 0x3c8d8100#32, 0x3c8e8101#32, 0xad400520#32, 0xf9402be9#32, 0xf90597fa#32, 0xf905cffc#32, 0x3c898100#32, 0x3c8a8101#32, 0xf9403be8#32, 0xf90557e9#32, 0xf9404be9#32, 0xf90553e8#32, 0xf9055be8#32, 0xf94067e8#32, 0xf90563e9#32, 0xf9401fe9#32, 0xf9055fe8#32, 0xf90567e8#32, 0xf94027e8#32, 0xf9056fe9#32, 0xf9056be8#32, 0xf90573e8#32, 0xa942a3e9#32, 0xf905d7fc#32, 0xf905e7f6#32, 0xf9059be8#32, 0xf9400be8#32, 0xf90577e9#32, 0xf9057fe9#32, 0xf905d3e8#32, 0x294423e9#32, 0xf905eff6#32, 0xfd05fbe8#32, 0xb90bb7e8#32, 0xf94007e8#32, 0xb90bb3e9#32, 0xb940d3e9#32, 0xf905dfe8#32, 0xb9401fe8#32, 0x7100013f#32, 0xb90bebe9#32, 0xb90bc3e8#32, 0xf94003e8#32, 0xf905ebe8#32, 0xb9401be8#32, 0xb90be3e8#32, 0x52800048#32, 0x1a890108#32, 0xb94047e9#32, 0xb90befe9#32, 0xb940bbe9#32, 0x6b09011f#32, 0x54000a81#32].flatMap leBytes32
    relocs := [
      { offset := 0x18, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x24, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x38, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x58, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x64, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x78, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xa4, kind := .call26, target := .atom rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, addend := 0 },
      { offset := 0xf8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x104, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x13c, kind := .call26, target := .atom rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, addend := 0 },
      { offset := 0x1ac, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x1b8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x1cc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x20c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x218, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x22c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x258, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x264, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x27c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x298, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x2a4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x2b8, kind := .call26, target := .sym "memcpy" false, addend := 0 }] }
#derive_code_word_tree mdpWin189cAtom

set_option maxRecDepth 200000 in
theorem mdpWin189cAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin189cAtom 0x189c = true := by decide

/-! ## 2. Spatial Layout Peeks, Cloned Option Packers, & Frame Bundles -/

@[expose] def MdpArgsBlock (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) : SepProp :=
  ptsToU64 p .full a.ctPtr ∗ ptsToU64 (p + 0x08#64) .full a.remoteAddrPtr ∗
  ptsToU64 (p + 0x10#64) .full a.localAddrPtr ∗ ptsToU64 (p + 0x18#64) .full a.sessionStorePtr ∗
  ptsToU64 (p + 0x20#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (p + 0x28#64) .full a.identityStorePtr ∗ ptsToU64 (p + 0x30#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (p + 0x38#64) .full a.preKeyStorePtr ∗ ptsToU64 (p + 0x40#64) .full (pl.atomAddr preKeyStoreVtAtom.id) ∗
  ptsToU64 (p + 0x48#64) .full a.signedPreKeyStorePtr ∗ ptsToU64 (p + 0x50#64) .full (pl.atomAddr signedPreKeyStoreVtAtom.id) ∗
  ptsToU64 (p + 0x58#64) .full a.kyberPreKeyStorePtr ∗ ptsToU64 (p + 0x60#64) .full (pl.atomAddr kyberPreKeyStoreVtAtom.id) ∗
  ptsToU64 (p + 0x68#64) .full a.csprngPtr

@[expose] def MdpPostCloneStackOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF : BitVec 64) (a : MdpArgs) (pm : PreKeySignalMessage) (sd : ProtoSessionData) : SepProp :=
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗ ptsToUninit (spF + 0xbc#64) 4 ∗
  ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
  ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
  ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
  ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗ ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗ ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
  ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗ SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
  ptsToUninit (spF + 0xbf8#64) 0x88

theorem reaches_finish_ex {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : MachineRegs → Prop} {R : MachineRegs → SepProp}
    (r : MachineRegs) (hq : Q r) (h : P ⊢ R r) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r', ⌜Q r'⌝ ∗ R r') :=
  Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hq h) (sepExists_intro (fun r' => ⌜Q r'⌝ ∗ R r') r)) (Reaches.refl onExit pc _)

@[local simp] theorem readSlice8_leBytes32_pair (x y : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 x ++ leBytes32 y) 0 8 = leBytes32 x ++ leBytes32 y := by
  unfold AtomSep.Pure.readSlice leBytes32; rfl

@[local simp] theorem word32_leBytes32_pair_0 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0 = x := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0) = leBytes32 x := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

@[local simp] theorem word32_leBytes32_pair_4 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4 = y := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4) = leBytes32 y := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 y)).take 4 = leBytes32 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

theorem ptsToU32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) = ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1) (by simp)).symm

@[expose] def regIdWord (sd : ProtoSessionData) : BitVec 64 :=
  sd.remoteRegistrationId.zeroExtend 64 ||| (sd.localRegistrationId.zeroExtend 64 <<< 32)

theorem ptsToU32_regIds_eq (p : BitVec 64) (sd : ProtoSessionData) :
    (ptsToU32 p .full sd.remoteRegistrationId ∗ ptsToU32 (p + 4#64) .full sd.localRegistrationId) =
      ptsToU64 p .full (regIdWord sd) := by
  dsimp only [regIdWord]
  rw [← ptsToU32_pair_u64 p _, zext32_or_shift32_lo, zext32_or_shift32_hi]

instance (priority := 90) stripMdpSub_disc64 {ctx : SepProp} {p : BitVec 64} {v : BitVec 64} :
    StripMdpSub ctx (ptsToU64 p .discarded v) emp := ⟨by sep_cancel⟩
instance (priority := 90) stripMdpSub_discPts {ctx : SepProp} {p : BitVec 64} {bs : List (BitVec 8)} :
    StripMdpSub ctx (ptsTo p .discarded bs) emp := ⟨by sep_cancel⟩

theorem reaches_with_maxLogSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (subAtom : CodeAtom) (startOff : Nat)
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hperm : P ⊢ ctx ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc (ctx ∗
      ptsToU64 ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).symAddr
        "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (reaches_pers_extract hlog hk)

theorem uninit_merge (addr : BitVec 64) (m n mn : Nat) (hmn : m + n = mn := by omega) (h : mn ≤ 2 ^ 64 := by omega) :
    (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) = ptsToUninit addr mn := by
  subst hmn; exact (ptsToUninit_add h).symm

theorem reaches_forget_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    {bs : List (BitVec 8)} (p : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post)
    (hperm : P ⊢ ptsTo p .full bs ∗ R := by
      try dsimp only [ptsToU8, ptsToU32, ptsToU64, ptsToU128]
      sep_frame; exact Entails.rfl)
    (hlen : bs.length = n := by first | rfl | simp) : Reaches onExit pc P post :=
  reaches_forget_ptsTo p n hperm hlen hk

theorem reaches_merge_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p : BitVec 64) (m n : Nat) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p (m + n) ∗ R) post) (h : m + n ≤ 2 ^ 64 := by omega)
    (hperm : P ⊢ (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ∗ R := by
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame; exact Entails.rfl) : Reaches onExit pc P post :=
  HandshakeClone0.reaches_merge_uninit p m n h hperm hk

theorem reaches_exit_sub {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    {P Q : SepProp} {post : BitVec 64 → SepProp} {pcSub : BitVec 64} (targetOff : BitVec 64)
    [hd : HasCtx ctx P] [hs : StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + targetOff) (ctx ∗ Q) post)
    (hpc : pcSub = pl.atomAddr messageDecryptPrekeyClosureAtom.id + targetOff := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; first | rfl | (congr 1; decide)) :
    Reaches onExit pcSub P post := exit_mdpSub (pl := pl) ctx targetOff hpc hk

@[expose] def Words96At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (bs.drop 0x10) 0) ∗
  ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (bs.drop 0x20) 0) ∗ ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 0x30) 0) ∗
  ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 0x40) 0) ∗ ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 0x50) 0)

@[expose] def Pairs96At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE (bs.drop 0x10) 0)) ∗
  ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (bs.drop 0x20) 0) ++ leBytes128 (word128OfBytesLE (bs.drop 0x30) 0)) ∗
  ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 0x40) 0) ++ leBytes128 (word128OfBytesLE (bs.drop 0x50) 0))

theorem ptsTo_eq_words96 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 96) :
    ptsTo p .full bs = Words96At p bs := by
  dsimp only [Words96At]
  rw [split_ptsTo_word128 p (n := 80) hl, split_ptsTo_word128 (p + 16#64) (n := 64) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 48) (by simp [hl]),
      split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 32) (by simp [hl]),
      split_ptsTo_word128 ((((p + 16#64) + 16#64) + 16#64) + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show ((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_eq_pairs96 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 96) :
    ptsTo p .full bs = Pairs96At p bs := by
  rw [ptsTo_eq_words96 p hl]; dsimp only [Words96At, Pairs96At]
  have h1 := ptsToU128_pair_eq p (word128OfBytesLE bs 0) (word128OfBytesLE (bs.drop 0x10) 0)
  have h2 := ptsToU128_pair_eq (p + 0x20#64) (word128OfBytesLE (bs.drop 0x20) 0) (word128OfBytesLE (bs.drop 0x30) 0)
  have h3 := ptsToU128_pair_eq (p + 0x40#64) (word128OfBytesLE (bs.drop 0x40) 0) (word128OfBytesLE (bs.drop 0x50) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
  rw [← h1, ← h2, ← h3]; simp only [sepConj_assoc]

@[expose] def Words104At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  Words96At p (bs.take 96) ∗ ptsToU64 (p + 0x60#64) .full (word64OfBytesLE (bs.drop 0x60) 0)

theorem ptsTo_eq_words104 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    ptsTo p .full bs = Words104At p bs := by
  have hbs : bs = bs.take 96 ++ bs.drop 96 := (List.take_append_drop 96 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 96) (bs2 := bs.drop 96) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 96).length = 0x60#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words96 p (by simp [hl]), split_ptsTo_word64 (p + 0x60#64) (n := 0) (by simp [hl]),
      show (bs.drop 96).drop 8 = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]; rfl

theorem peek_rustVecU8_len (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own; refine sepExists_elim fun c => sepExists_elim fun b => ?_
  refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem peek_rustVecU8_cap_len (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length)) -∗
          RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own; refine sepExists_elim fun c => sepExists_elim fun b => ?_
  refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ c); rw [pure_eq_emp hp.2.2.1, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 p .full _ ∗ ptsToU64 (p + 16#64) .full _ ∗ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem peek_vecProtoChain_len (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) -∗ VecProtoChainOwn block p .full chs) := by
  unfold VecProtoChainOwn; refine sepExists_elim fun c => sepExists_elim fun b => ?_
  refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem repack_vec_empty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) {bs : List (BitVec 8)} (h0 : bs.length = 0) :
    (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) -∗ RustVecU8Own block p .full bs)) ⊢
    RustVecU8Own block p .full bs ∗ ClonedVecParts block 1#64 bs := by
  have hnil := List.eq_nil_of_length_eq_zero h0
  exact Entails.trans (sepImp_mp_swap _ _) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (sepConj_mono_right _ (hnil ▸ clonedVecParts_empty block)))

theorem unpack_rustVecU8_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ buf : BitVec 64, ⌜buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
        ((ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  conv => lhs; unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp (show buf.toNat + bs.length ≤ 2 ^ 64 by omega), emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full _ ∗ ptsTo buf .full bs ∗ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := bs) ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

theorem repack_vec_nonempty (block : BitVec 64 → Nat → SepProp) (p buf outBuf : BitVec 64) {bs : List (BitVec 8)}
    (hne0 : bs.length ≠ 0) (h63 : bs.length < 2 ^ 63) (ho_ne : outBuf ≠ 0#64) (ho_bnd : outBuf.toNat + bs.length ≤ 2 ^ 64) :
    ((ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) ∗
      ((ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) -∗
        RustVecU8Own block p .full bs) ∗ ptsTo outBuf .full bs ∗ block outBuf bs.length) ⊢
    RustVecU8Own block p .full bs ∗ ClonedVecParts block outBuf bs :=
  Entails.trans (by sep_perm)
    (sepConj_mono
      (sepImp_mp_swap (ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) _)
      (clonedVecParts_nonempty hne0 h63 ho_ne ho_bnd))

theorem protoChain_peek_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ch : ProtoChainData) :
    ProtoChainOwn block p .full ch ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 p .full (BitVec.ofNat 64 cap) -∗ ProtoChainOwn block p .full ch) := by
  conv => lhs; unfold ProtoChainOwn; rw [RustVecU8Own]
  refine pure_sepConj_elim_left fun hp104 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
  simp only [sepConj_assoc, ↓reduceIte]; refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap); rw [pure_eq_emp hc63, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  have hvec := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := ch.senderRatchetKey) ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [↓reduceIte] at hvec
  refine Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hvec) ?_)
  unfold ProtoChainOwn; rw [pure_eq_emp hp104, emp_sepConj]; sep_perm

theorem pksm_peek_msgVer (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac)
    (pm : PreKeySignalMessage) (addrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr dq pm addrs ⊢
      ptsToU8 (ptr + 0x70#64) dq pm.message.messageVersion ∗
        (ptsToU8 (ptr + 0x70#64) dq pm.message.messageVersion -∗ PreKeySignalMessageOwn block ptr dq pm addrs) := by
  conv => lhs; unfold PreKeySignalMessageOwn SignalMessageOwn
  refine sepExists_elim fun pad7 => ?_; refine pure_sepConj_elim_left fun hp1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun padSm => ?_
  simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hp2 => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU8 (ptr + 0x70#64) dq pm.message.messageVersion ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7); rw [pure_eq_emp hp1, emp_sepConj]
  have hsm : (RustVecU8Own block ptr dq pm.message.pqRatchet ∗ RustBoxSliceOwn block (ptr + 0x18#64) dq pm.message.ciphertext ∗
      RustBoxSliceOwn block (ptr + 0x28#64) dq pm.message.serialized ∗ PublicKeyAt (ptr + 0x38#64) dq pm.message.senderRatchetKey ∗
      OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗ ptsToU32 (ptr + 0x68#64) dq pm.message.counter ∗
      ptsToU32 (ptr + 0x6c#64) dq pm.message.previousCounter ∗ ptsToU8 (ptr + 0x70#64) dq pm.message.messageVersion ∗
      ptsTo (ptr + 0x71#64) dq padSm) ⊢ SignalMessageOwn block ptr dq pm.message addrs := by
    unfold SignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ padSm); rw [pure_eq_emp hp2, emp_sepConj]; sep_perm
  exact Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hsm) (by sep_perm))

@[expose] def ppkIdBytes (optId : Option (BitVec 32)) (padOpt : List (BitVec 8)) : List (BitVec 8) :=
  match optId with | none => leBytes32 0#32 ++ padOpt | some id => leBytes32 1#32 ++ leBytes32 id

theorem ppkIdField_eq_u32_pair (r : BitVec 64) (optId : Option (BitVec 32)) (padOpt : List (BitVec 8))
    (hr : r.toNat + 8 ≤ 2 ^ 64) (hpad : Option.elim optId (padOpt.length = 4) (fun _ => True)) :
    (match optId with
     | none => ptsToU32 r .full 0#32 ∗ ptsTo (r + 4#64) .full padOpt
     | some id => ptsToU32 r .full 1#32 ∗ ptsToU32 (r + 4#64) .full id) =
      (ptsToU32 r .full (word32OfBytesLE (ppkIdBytes optId padOpt) 0) ∗
        ptsToU32 (r + 4#64) .full (word32OfBytesLE ((ppkIdBytes optId padOpt).drop 4) 0)) := by
  have hl8 : (ppkIdBytes optId padOpt).length = 8 := by cases optId <;> simp only [ppkIdBytes, Option.elim] at hpad ⊢ <;> simp [hpad]
  have hrhs : ptsTo r .full (ppkIdBytes optId padOpt) =
      (ptsToU32 r .full (word32OfBytesLE (ppkIdBytes optId padOpt) 0) ∗
        ptsToU32 (r + 4#64) .full (word32OfBytesLE ((ppkIdBytes optId padOpt).drop 4) 0)) := by
    rw [split_ptsTo_word32 r (n := 4) hl8, split_ptsTo_word32 (r + 4#64) (n := 0) (by simp [hl8]),
        show ((ppkIdBytes optId padOpt).drop 4).drop 4 = [] by simp [hl8], AtomSep.ptsTo_nil, sepConj_emp]
  rw [← hrhs]
  have _ := hr
  cases optId with
  | none =>
    dsimp only [ppkIdBytes, ptsToU32, Option.elim] at hpad ⊢
    exact (ptsTo_append (addr := r) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := padOpt) (by simp [hpad])).symm
  | some id =>
    dsimp only [ppkIdBytes, ptsToU32]
    exact (ptsTo_append (addr := r) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm

@[expose] def ClonedOptPpkParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf wTs : BitVec 64) (wOpt0 wOpt1 wSpk : BitVec 32) : Option ProtoPendingPreKeyData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some ppk =>
    ∃ₛ padOpt : List (BitVec 8),
      ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => True) ∧
        wCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wOpt0 = word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0 ∧
        wOpt1 = word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0 ∧ wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗
      ClonedVecParts block wBuf ppk.baseKey

theorem pack_clonedOptPpkParts {block : BitVec 64 → Nat → SepProp}
    {p wCap wBuf wTs : BitVec 64} {wOpt0 wOpt1 wSpk : BitVec 32} {padEnd : List (BitVec 8)}
    {opt : Option ProtoPendingPreKeyData} (hbnd : p.toNat + 48 ≤ 2 ^ 64) (hpad : padEnd.length = 4) :
    (ptsToU64 p .full wCap ∗ ptsToU64 (p + 8#64) .full wBuf ∗ ptsToU64 (p + 16#64) .full wCap ∗
      ptsToU32 (p + 24#64) .full wOpt0 ∗ ptsToU32 (p + 28#64) .full wOpt1 ∗ ptsToU64 (p + 32#64) .full wTs ∗
      ptsToU32 (p + 40#64) .full wSpk ∗ ptsTo (p + 44#64) .full padEnd ∗ ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk opt) ⊢
    OptPendingPreKeyOwn block p .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    let t := ((((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wOpt0) ++ leBytes32 wOpt1) ++ leBytes64 wTs) ++ leBytes32 wSpk ++ padEnd
    have ha1 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have ha2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) (bs2 := leBytes32 wOpt0) (by simp)).symm
    have ha3 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := (leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wOpt0) (bs2 := leBytes32 wOpt1) (by simp)).symm
    have ha4 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := ((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wOpt0) ++ leBytes32 wOpt1) (bs2 := leBytes64 wTs) (by simp)).symm
    have ha5 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := (((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wOpt0) ++ leBytes32 wOpt1) ++ leBytes64 wTs) (bs2 := leBytes32 wSpk) (by simp)).symm
    have ha6 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := ((((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wOpt0) ++ leBytes32 wOpt1) ++ leBytes64 wTs) ++ leBytes32 wSpk) (bs2 := padEnd) (by simp [hpad])).symm
    simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, show ∀ x, (leBytes32 x).length = 4 by simp, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2 ha3 ha4 ha5 ha6
    refine Entails.trans ?_ (sepExists_intro _ t)
    rw [pure_eq_emp ⟨hbnd, by dsimp only [t]; simp [hpad]⟩, emp_sepConj]; dsimp only [t]
    rw [← ha6, ← ha5, ← ha4, ← ha3, ← ha2, ← ha1]; sep_perm
  | some ppk =>
    dsimp only [ClonedOptPpkParts]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (∃ₛ padOpt : List (BitVec 8),
        ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => True) ∧
          wCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wOpt0 = word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0 ∧
          wOpt1 = word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0 ∧ wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗
        ClonedVecParts block wBuf ppk.baseKey) ∗ _) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun padOpt => ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜(match ppk.preKeyId with | none => padOpt.length = 4 | some _ => True) ∧
        wCap = BitVec.ofNat 64 ppk.baseKey.length ∧ wOpt0 = word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0 ∧
        wOpt1 = word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0 ∧ wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hpOpt, hc, ho0, ho1, hts, hspk⟩ => ?_)
    subst hc ho0 ho1 hts hspk
    dsimp only [OptPendingPreKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]
    rcases hpk : ppk.preKeyId with _ | id
    · simp only [hpk] at hpOpt ⊢
      have hpair := (ppkIdField_eq_u32_pair (p + 24#64) none padOpt (by bv_omega) hpOpt).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair
      sep_rw [hpair, pack_clonedVecParts (by omega : p.toNat + 24 ≤ 2 ^ 64)]
      have hex : (ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padOpt) ⊢
          ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId := by
        refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp hpOpt, emp_sepConj]; exact Entails.rfl
      sep_rw [hex]; sep_perm
    · simp only [hpk] at hpOpt ⊢
      have hpair := (ppkIdField_eq_u32_pair (p + 24#64) (some id) padOpt (by bv_omega) trivial).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair
      sep_rw [hpair, pack_clonedVecParts (by omega : p.toNat + 24 ≤ 2 ^ 64)]; sep_perm

@[expose] def ClonedOptPkpParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf : BitVec 64) (wId : BitVec 32) : Option ProtoPendingKyberData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some pkp => ⌜wCap = BitVec.ofNat 64 pkp.ciphertext.length ∧ wId = pkp.preKeyId⌝ ∗ ClonedVecParts block wBuf pkp.ciphertext

theorem pack_clonedOptPkpParts {block : BitVec 64 → Nat → SepProp}
    {p wCap wBuf : BitVec 64} {wId : BitVec 32} {pad : List (BitVec 8)}
    {opt : Option ProtoPendingKyberData} (hbnd : p.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 p .full wCap ∗ ptsToU64 (p + 8#64) .full wBuf ∗ ptsToU64 (p + 16#64) .full wCap ∗
      ptsToU32 (p + 24#64) .full wId ∗ ptsTo (p + 28#64) .full pad ∗ ClonedOptPkpParts block wCap wBuf wId opt) ⊢
    OptPendingKyberOwn block p .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPkpParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ _) (pure_sepConj_elim_left fun hw => ?_)
    subst hw
    have ha1 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have ha2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) (bs2 := leBytes32 wId) (by simp)).symm
    have ha3 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := (leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wId) (bs2 := pad) (by simp [hpad])).symm
    simp only [List.length_append, show ∀ x, (leBytes64 x).length = 8 by simp, show ∀ x, (leBytes32 x).length = 4 by simp, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2 ha3
    refine Entails.trans ?_ (sepExists_intro _ (((leBytes64 wBuf ++ leBytes64 vecNoneNicheWord) ++ leBytes32 wId) ++ pad))
    rw [pure_eq_emp ⟨hbnd, by simp [hpad]⟩, emp_sepConj, ← ha3, ← ha2, ← ha1]; sep_perm
  | some pkp =>
    dsimp only [ClonedOptPkpParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜wCap = BitVec.ofNat 64 pkp.ciphertext.length ∧ wId = pkp.preKeyId⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hc, hi⟩ => ?_)
    subst hc hi; refine Entails.trans ?_ (sepExists_intro _ pad)
    rw [pure_eq_emp ⟨hbnd, hpad⟩, emp_sepConj]; sep_rw [pack_clonedVecParts (by omega : p.toNat + 24 ≤ 2 ^ 64)]; sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
