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
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import LibsignalBinary.Proofs.Protocol.SessionEncode1
public import LibsignalBinary.Proofs.Protocol.SessionRecord1
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3a
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.Bug20Clone
public import BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.RatchetDecrypt1
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt
import LibsignalBinary.Proofs.Cli.RatchetDecrypt
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.FsEquiv

/-!
# Zero-Excuse Live-ELF Whisper Receive Driver for `Natural/Bug20` (`WhisperRecvExec`)

Image-free (`0` `GeneratedLean.BugInjectionMutant*`, `0` `Symbolic.*`, `0`
`SampleNttExcuseCtx`) whole-process `.gib2` Whisper (`wireWhisper`) `recv`
driver & bridge for `Natural/Bug20` (`skipped-message-key-find-without-remove`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Pure
open CryptoGames.HMAC CryptoGames.LibsignalSession
open CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoVerification.LibsignalSpqrV1 (
  recv recvKeyToSalt? spqrDeps spqrHkdfWith spqrV1 spqrV1Assembled toSpqrModel
)
open CryptoVerification.SignalSession
open LibsignalBinary.Proofs.LinkBase LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Wire.Spec LibsignalBinary.Proofs.Protocol.Placement
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  vecU8ClonePhysCost vecU8CloneSlotsCost optChainKeyClonePhysCost optChainKeyCloneSlotsCost
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (
  chainCost mkCost mkSliceCost optCkCost protoChainCloneAtom
  protoChainCloneCostSpec vecMkCost vecU8Cost
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 LibsignalBinary.Proofs.Protocol.PoolAlloc1
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a LibsignalBinary.Proofs.Protocol.PoolAlloc2
open LibsignalBinary.Proofs.Protocol.PoolAlloc3a LibsignalBinary.Proofs.Protocol.TripleRatchet10a
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.StoresSpecs LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetDecSignalDom ratchetDecSignalEval ratchetIsSelfSend ratchetPhys ratchetSlots
)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1
open LibsignalBinary.Proofs.Cli.MainRunDefs LibsignalBinary.Proofs.Cli.MainExecDefs
open LibsignalBinary.Proofs.Cli.MainExecStartup2 LibsignalBinary.Proofs.Cli.MainExecStartup
open LibsignalBinary.Proofs.Cli.MainDeps LibsignalBinary.Proofs.Cli.MainBridge1
open LibsignalBinary.Proofs.Cli.MainBridge2 LibsignalBinary.Proofs.Cli.MainBridge3
open LibsignalBinary.Proofs.Cli.MainBridge5 LibsignalBinary.Proofs.Cli.MainBridge8
open LibsignalBinary.Proofs.Cli.AddressParamDefs LibsignalBinary.Proofs.Cli.LinkBudgets
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 LibsignalBinary.Proofs.Cli.LinkExtProtocol
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv LibsignalBinary.Proofs.Cli.LinkPureLaws
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec
open BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
open BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp
open BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp (
  bug20ChainCloneAtom bug20MkCloneRefId
)
open BugInjection.Proofs.Computational.Tier1a.Bug20Clone
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp (bug20ConsumeMkAtom)
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk
open BugInjection.Proofs.Computational.Tier1a.FastPEParams
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure
open BugInjection.Proofs.Computational.Tier1a.Witnesses

/-! ## 1. Amortized `Bug20` `Chain::clone` on `CodecCloneHeap64` (`352` B) -/

private theorem b20_vecU8Cost_amPhys (bs : List (BitVec 8)) :
    vecU8Cost amortizedAllocPhys bs = amortizedVecClonePhys bs := by
  by_cases h0 : bs.length = 0 <;> simp [vecU8Cost, amortizedVecClonePhys, amortizedAllocPhys, h0]

private theorem b20_vecU8Cost_amSlots64 (bs : List (BitVec 8)) :
    vecU8Cost amortizedAllocSlots64 bs = amortizedVecCloneSlots64 bs := by
  by_cases h0 : bs.length = 0 <;> simp [vecU8Cost, amortizedVecCloneSlots64, amortizedAllocSlots64, h0]

private theorem b20_vecU8Cost_std64 (bs : List (BitVec 8)) :
    vecU8Cost (fun n => 64 * mallocSlotsCost n) bs = 64 * vecU8CloneSlotsCost bs := by
  by_cases h0 : bs.length = 0 <;> simp [vecU8Cost, vecU8CloneSlotsCost, h0]

private theorem b20_mkSliceCost_amPhys :
    ∀ mks, mkSliceCost amortizedAllocPhys mks = amortizedMkSliceClonePhys mks
  | [] => rfl
  | _ :: mks => by
    simp only [mkSliceCost, amortizedMkSliceClonePhys, mkCost, amortizedMkClonePhys,
      b20_vecU8Cost_amPhys, b20_mkSliceCost_amPhys mks]

private theorem b20_mkSliceCost_amSlots64 :
    ∀ mks, mkSliceCost amortizedAllocSlots64 mks = amortizedMkSliceCloneSlots64 mks
  | [] => rfl
  | _ :: mks => by
    simp only [mkSliceCost, amortizedMkSliceCloneSlots64, mkCost, amortizedMkCloneSlots64,
      b20_vecU8Cost_amSlots64, b20_mkSliceCost_amSlots64 mks]

private theorem b20_chainCost_amPhys (ch : ProtoChainData) :
    chainCost mallocPhysCost amortizedAllocPhys ch = amortizedProtoChainClonePhys ch := by
  dsimp only [chainCost, amortizedProtoChainClonePhys, vecMkCost, amortizedVecMkClonePhys,
    optCkCost, optChainKeyClonePhysCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8ClonePhysCost, b20_mkSliceCost_amPhys]

private theorem b20_chainCost_amSlots64 (ch : ProtoChainData) :
    chainCost (fun n => 64 * mallocSlotsCost n) amortizedAllocSlots64 ch =
      amortizedProtoChainCloneSlots64 ch := by
  dsimp only [chainCost, amortizedProtoChainCloneSlots64, vecMkCost, amortizedVecMkCloneSlots64,
    optCkCost, optChainKeyCloneSlotsCost]
  cases ch.chainKey <;> simp [b20_vecU8Cost_std64, b20_mkSliceCost_amSlots64]

/-- Instantiates `Bug20Clone.bug20_chain_clone_unified_ok` on `CodecCloneHeap64` (`352` B). -/
theorem bug20_chain_clone_amortized_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (P : Outcome → Prop) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hchainCode : LoadedCtx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hmkCode : LoadedCtx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hsymChain : pl.atomAddr protoChainCloneAtom.id = pl.atomAddr bug20ChainCloneAtom.id)
    (hsymMk : pl.atomAddr bug20MkCloneRefId = pl.atomAddr bug20MkCloneAtom.id)
    (hnoVenChain : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (hnoVenMk : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (dq : Dfrac) (pa5 sa5 : Nat) (sret src : BitVec 64)
    (ch : ProtoChainData) (paC saC : Nat) :
    let hpl := cliStartupPlacement_of_full hfull
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mRaw := cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) mainCtx
      (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block mRaw.Block
        amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64 sret src dq ch paC saC
        mRaw.mallocStackNeed 352) := by
  intro hpl onExit m mRaw mainCtx
  have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp_ctx := Entails.trans hload_proj hload
  have hrt_ctx := nonProtocol_to_runtime hnp_ctx
  have hmRaw_ctx : mainCtx ⊢ mRaw.Ctx := by
    dsimp only [mainCtx, CliMainStartupCtx, m, cliMkMallocngGib2, mRaw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame]; sep_cancel
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp_ctx
  have hch := bug20_chain_clone_unified_ok (CodecCloneHeap64 γ pl pa5 sa5)
    (MallocngBlock γ) (MallocngBlock γ) 4880 mallocPhysCost (fun n => 64 * mallocSlotsCost n)
    amortizedAllocPhys amortizedAllocSlots64 sret src dq ch paC saC
    (Entails.trans hload_proj hchainCode) hnoVenChain
    (fun pa sa => rust_alloc_std64_cloneHeap_in_runtime_ctx (onExit := onExit)
      hpl.full.mallocng _ _ _ _ _ _ γ hpl.full.runtime hrt_ctx hmRaw_ctx pa5 sa5 pa sa)
    hshim (fun bs => hmc dq bs)
    (fun sretP srcP mk pa sa => by
      rw [hsymMk]
      exact bug20_mk_clone_unified_ok (CodecCloneHeap64 γ pl pa5 sa5)
        (MallocngBlock γ) (MallocngBlock γ) 4880 amortizedAllocPhys amortizedAllocSlots64
        sretP srcP dq mk pa sa (Entails.trans hload_proj hmkCode) hnoVenMk
        (fun pa1 sa1 => rust_alloc_amortized64_cloneHeap_in_runtime_ctx (onExit := onExit)
          hpl.full.mallocng _ _ _ _ _ _ γ hpl.full.runtime hrt_ctx hmRaw_ctx pa5 sa5 pa1 sa1)
        hshim hmc)
  rw [hsymChain]
  have heq : protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) (MallocngBlock γ)
      (MallocngBlock γ) (chainCost mallocPhysCost amortizedAllocPhys)
      (chainCost (fun n => 64 * mallocSlotsCost n) amortizedAllocSlots64) sret src dq ch paC saC 4880 352 =
      protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block mRaw.Block
        amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
        sret src dq ch paC saC mRaw.mallocStackNeed 352 := by
    dsimp only [protoChainCloneCostSpec]; rw [b20_chainCost_amPhys, b20_chainCost_amSlots64]; rfl
  exact heq ▸ hch

/-! ## 2. Whisper Receive-Only `CliHrmModelOps` & `.gib2` Driver -/

/-- `CliHrmModelOps` with only `decSignalDom`/`decSignalEval` active. -/
noncomputable def recvWhisperOnlyHrmOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (hrmStack : Nat) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
  encDom := fun _ _ _ _ _ _ _ _ _ _ => False
  encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decSignalDom := ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops
  decSignalEval := ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops
  initPhys := LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys pops sops
  initSlots := LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots pops sops
  hrmPhys := fun n => Nat.max (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys pops sops n)
    (ratchetPhys pops sops n)
  hrmSlots := fun n => Nat.max (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots pops sops n)
    (ratchetSlots pops sops n)
  hrmStack := hrmStack

/-- Zero-excuse whole-process `.gib2` Whisper (`wireWhisper`) `recv` driver. -/
theorem cli_mutant_recv_whisper_runsTo {elf : ElfImage} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (_hcap : (wireWhisper :: body).length ≤ stdinCapBytes)
    (pops : CliProtocolModelOps)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl)
    (hp_cmP : pops.consumeMkPhys = cliProtocolOps.consumeMkPhys := by rfl)
    (hp_cmS : pops.consumeMkSlots = cliProtocolOps.consumeMkSlots := by rfl)
    (hp_srP : pops.spqrRecvPhys = cliProtocolOps.spqrRecvPhys := by rfl)
    (hp_srS : pops.spqrRecvSlots = cliProtocolOps.spqrRecvSlots := by rfl)
    (hp_tfP : pops.tryFromPhys = cliProtocolOps.tryFromPhys := by rfl)
    (hp_tfS : pops.tryFromSlots = cliProtocolOps.tryFromSlots := by rfl)
    (hpre :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
        (hrmStackMax pops recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wireWhisper :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wireWhisper :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hloaded_try : LoadedCtx ⊢ CliTryDecryptCodeCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_serCore : LoadedCtx ⊢ ProtocolSessionSerializeCoreCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hchain_cb :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wireWhisper :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64) (dq : Dfrac) (pa5 sa5 : Nat)
        (sret src : BitVec 64) (ch : ProtoChainData) (paC saC : Nat),
        let hpl := cliStartupPlacement_of_full hfull
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 hpl s0.sp inp (· = o) phdrAddr phnum γ
        let mRaw := cliMkMallocngGib2Raw hpl s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) mainCtx
          (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) mRaw.Block mRaw.Block
            amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64 sret src dq ch paC saC
            mRaw.mallocStackNeed 352))
    (hproto_cb :
      let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wireWhisper :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64) (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops abortPre)
    (hp_tfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (hp_tfEval : pops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec := by rfl)
    (hp_pksm : pops.allowPksmTryFrom := by trivial)
    (hmlkem : pops.allowMlKem := by trivial) :
    let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvWhisperOnlyHrmOps pops recvMutStoresSpqrOps
      (hrmStackMax pops recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wireWhisper :: body)
    CliRunsTo elf inp o ∧ cliRun elf inp = some o := by
  intro inp fs0 hops o
  obtain ⟨hpa_ok, hsa_ok, hstack_main⟩ := cli_recv_default_budgets pops hops
    (wireWhisper :: body).length rfl rfl rfl rfl rfl hp_phys hp_slots hp_stk
    hp_cmP hp_cmS hp_srP hp_srS hp_tfP hp_tfS
  exact cli_mutant_recv_core_runsTo hfull htls hrt hwf hentry hphdr hphent hphnum hbrk
    st hparty hdom wireWhisper body rc pops hops hpa_ok hsa_ok hstack_main hpre hcarve
    hloaded_np hwritable
    (fun s0 hload γ lseFlag featWord hnz => by
      let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, s0.sp, phnum, phdrBytes,
        tdataBytes, LoadedCtx, inp, (· = o), γ, lseFlag, featWord, hfull, inferInstance⟩
      have hproto := hproto_cb s0 hload γ lseFlag featWord hnz
      obtain ⟨hs, hleaf⟩ := cli_recv_stores_spqr_gen e hplFmt hsyms hrt hwire
        hloaded_np hloaded_dirPut hloaded_prot hloaded_fmt
        (fun sr recP dq prev curr pa sa =>
          cli_session_record_serialize_of_chain (chainStack := 352) e.hpl hrt hwire
            hloaded_np hloaded_prot hloaded_serCore sr recP dq prev curr pa sa
            (hchain_cb s0 hload γ lseFlag featWord hnz dq))
        pops e.abortPre hexc_f hspqr_term hp_phys hp_slots hp_stk
      have hrt_ctx := nonProtocol_to_runtime (e.toLoaded hloaded_np)
      have hhrm_ctx := e.toLoaded hloaded_hrm
      have hrd_ctx := cliHrmLoadedCtx_to_ratchetDecrypt hhrm_ctx
      have hpool_rd : RatchetSmallPool _ pl e.mainCtx e.m :=
        ratchetSmallPool_withFrame
          (ratchetSmallPool_of_ratchetDecrypt e.hpl.full.mallocng
            _ _ _ _ _ 0#8 γ e.hpl.cliAll.hrm hrd_ctx hrt_ctx e.toMRawCtx)
          (cliShaHwStorageInv pl)
      obtain ⟨_, _, hstk_rat⟩ := hrmStack_bounds e.m pops recvMutStoresSpqrOps
      exact ⟨hproto, hs, hleaf,
        { initiate_ok := vacuous_initiate_ok e.m hops (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_prekey_ok := vacuous_decrypt_prekey_ok e.m hops
            (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
          encrypt_ok := vacuous_encrypt_ok e.m hops (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_signal_ok := fun sr smP rP lP sP idP nx dqSm dqR dqL dqF
              dqT ent sm smA rn rd ln ld c1 c2 c3 tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.RatchetDecrypt.ratchet_decrypt_signal_of_try_ok
              e.m hpool_rd realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps hops
              (CliAbortRunEnv e.abortTidEnv) sr smP rP lP sP idP nx dqSm dqR dqL dqF dqT
              ent sm smA rn rd ln ld c1 c2 c3 tp_ pa sa e.hpl.cliAll.hrm hrd_ctx e.toMCtx
              hproto hs (fun curEnt => cliAbortRunEnv_with_fsEntries e.abortTidEnv curEnt)
              (fun sretP stateP senderP receiverP smP_ nextP dS dR dSm dTp
                  sd0 sm0 smA0 mT sT sNm sDv rNm rDv tp0 pA sA =>
                LibsignalBinary.Proofs.Cli.RatchetTryDecrypt.ratchet_try_decrypt_with_state_ok
                  e.m realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps e.abortPre
                  e.hpl.cliAll.hrm hndef_mc hhrm_ctx (e.toLoaded hloaded_try) hrt_ctx e.toMCtx
                  hproto hs sretP stateP senderP receiverP smP_ nextP dS dR dSm dTp sd0 sm0
                  smA0 mT sT sNm sDv rNm rDv tp0 pA sA hevict hcommit hmlkem)
              rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _) hstk_rat }⟩)
    hp_tfDom hp_tfEval hp_pksm

/-! ## 3. `Natural/Bug20` `CliProtocolModelOps` & `CliExtProtocol` Builder -/

/-- Domain predicate for `Natural/Bug20`'s mutated `consume_message_key`. -/
def bug20ConsumeMkDom (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (_mt : MessageType) (rs : RatchetState) : Prop :=
  counter < ck.index ∧
  ∃ idx rc k rest,
    rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some idx ∧
    rs.receiverChains[idx]? = some rc ∧ rc.messageKeys = k :: rest ∧
    k.counter = counter ∧ k.seed.length = 32

/-- Zero-excuse `Natural/Bug20` `CliProtocolModelOps`. -/
noncomputable def recvBug20Ops : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
    cliProtocolOps.tryDecryptPred (fun _ _ _ _ _ _ _ => False)
    cliProtocolOps.bobEval cliProtocolOps.createChainEval
    ⟨bug20ConsumeMkEval, bug20ConsumeMk_seed_len_lt⟩ bug20ConsumeMkDom
    cliProtocolOps.verifyMacEval cliProtocolOps.deriveKeys (allowSetUnack := False)

/-- Zero-excuse `Natural/Bug20` `CliExtProtocol` constructor. -/
theorem cliExtProtocol_recv_bug20 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcode20 : LoadedCtx ⊢ CodeAtomLoaded bug20ConsumeMkAtom pl)
    (hmkCode : LoadedCtx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hsym20 : pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.ratchetConsumeMessageKeySym =
      pl.atomAddr bug20ConsumeMkAtom.id)
    (hsymMk : pl.atomAddr bug20MkCloneRefId = pl.atomAddr bug20MkCloneAtom.id)
    (hnoVen20 : ∀ off, pl.veneerAt bug20ConsumeMkAtom.id off = none)
    (hnoVenMk : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K recvBug20Ops abortPre := by
  let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, sp0, phnum, phdrBytes, tdataBytes,
    LoadedCtx, i, P, γ, lseFlag, featWord, hfull, inferInstance⟩
  refine cliExtProtocol_recv_base e
    ⟨hplFmt, hrt, hwire, hload, hprot, hset_ctx, hfind_ctx, hcodecs, hderive_ctx, hmkg_ctx, hfmt_load⟩
    (fun _ _ _ _ _ _ _ => False) cliProtocolOps.bobEval cliProtocolOps.createChainEval
    ⟨bug20ConsumeMkEval, bug20ConsumeMk_seed_len_lt⟩ bug20ConsumeMkDom
    (cli_init_bob_vacuous e.m cliProtocolOps.bobPreDecapsOk cliProtocolOps.bobEval)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) e.hpl hrt hwire hload hprot hrc_ctx) ?_
  intro sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa rb cap hsp hneed
  refine Reaches.assert_pure (φ := dqCk = .full ∧ bug20ConsumeMkDom ek ck ctr mt rs) ?_
      fun ⟨hdq, hdom⟩ => ?_
  · dsimp only [ratchetConsumeMessageKeySpec]
    exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
        (pure_elim fun h => pure_intro ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩))))
  subst hdq; rcases hdom with ⟨hctrLt, idx, rc, k, rest, hidx, hrc, hmks, hkCtr, hkSeed32⟩
  rw [hsym20]
  have hms : e.m.mallocStackNeed = 4880 := rfl
  have hnp := e.toLoaded hload
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := e.onExit) hfull hnp
  have hok := bug20_consume_message_key_lt_head_ok realCrypto.F e.m
    sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqA rs ek ck ctr mt addr pa sa
    cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots cliProtocolOps.callStack
    idx rc k rest hctrLt hidx hrc hmks hkCtr (by omega) (by rw [hkSeed32]; decide)
    (by rw [hkSeed32]; dsimp only [cliProtocolOps, mallocPhysCost]; decide)
    (by rw [hkSeed32]; dsimp only [cliProtocolOps, mallocSlotsCost]; decide)
    (by rw [hms]; dsimp only [cliProtocolOps]; decide)
    (e.toLoaded hcode20) hnoVen20 (cli_find_rc_idx_of_loaded e hwire hload hprot hfind_ctx)
    (fun dstP srcP dqM mk pa' sa' => by
      rw [show pl.atomAddr BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp.bug20MkCloneRefId =
        pl.atomAddr bug20MkCloneAtom.id from hsymMk]
      exact bug20_mk_clone_ok e.m e.m.Block dstP srcP dqM mk pa' sa' (e.toLoaded hmkCode) hnoVenMk
        (fun pa1 sa1 => hrt.rust_alloc_ok e.m pa1 sa1 hrt_ctx e.toMCtx)
        (hrt.rust_no_alloc_shim_ok (onExit := e.onExit) hrt_ctx) hmc)
  have hok_eval : bug20ConsumeMkEval realCrypto.F ek ck ctr mt rs = (.ok k, rs) := by
    unfold bug20ConsumeMkEval
    simp only [hctrLt, ↓reduceIte, hidx, hrc, hmks, List.find?, hkCtr, beq_self_eq_true]
  exact (hok.conseq (Nat.le_refl cliProtocolOps.callStack)
    (fun _ => by
      dsimp only [ratchetConsumeMessageKeySpec, Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
      rw [hok_eval]; simp only [reduceCtorEq, ↓reduceIte, sepConj_emp]
      exact sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, h17, h18⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h17, h18⟩))
    (fun _ _ => by
      dsimp only [ratchetConsumeMessageKeySpec, Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
      rw [hok_eval]; simp only [reduceCtorEq, ↓reduceIte]; exact Entails.rfl)) rb cap hsp hneed

/-! ## 4. Certified `Natural/Bug20` Whisper Bridge (`bobStSkipped + cleanMsg20_0`) -/

private def bug20ConsumeMkCheckBool (rcs : List ReceiverChain) (ek : PublicKey)
    (ctr : BitVec 32) : Bool :=
  let rs : RatchetState := ⟨0#256, none, rcs, 0#32, 25000⟩
  match rs.findReceiverChainKey ek with
  | .ok (some ck) =>
    decide (ctr < ck.index) &&
    match rcs.findIdx? (fun c => c.senderRatchetKey == ek) with
    | some idx =>
      match rcs[idx]? with
      | some rc =>
        match rc.messageKeys with
        | k :: _ => (k.counter == ctr) && (k.seed.length == 32)
        | [] => false
      | none => false
    | none => false
  | _ => false

theorem bobSkippedSd0_spqrRecvNoHdrDom_bool :
    spqrRecvNoHdrDomBool bobSkippedSd0.pqRatchetState cleanSm20_0.pqRatchet = true := by
  decide +kernel

private theorem bobSkippedSd0_cmk_and_ids :
    bug20ConsumeMkCheckBool (bobSkippedSd0.receiverChains.filterMap protoReceiverChainDecode?)
      cleanSm20_0.senderRatchetKey cleanSm20_0.counter = true ∧
    bobSkippedSd0.localIdentityPublic = bobIk0.serialize ∧
    bobSkippedSd0.remoteIdentityPublic = aliceIk0.serialize ∧
    bobSkippedSd0.sessionVersion = 4#32 ∧ cleanSm20_0.messageVersion = 4#8 := by
  decide +kernel

private theorem bug20_cmk_dom_of_checkBool {rs : RatchetState} {ek : PublicKey} {ctr : BitVec 32}
    (hb : bug20ConsumeMkCheckBool rs.receiverChains ek ctr = true) :
    (∀ ck mt, (rs.findReceiverChainKey ek).toOption = some (some ck) →
      bug20ConsumeMkDom ek ck ctr mt rs) ∧
    (rs.findReceiverChainKey ek).toOption ≠ some none := by
  unfold bug20ConsumeMkCheckBool at hb; dsimp only at hb
  have hfeq : (RatchetState.mk 0#256 none rs.receiverChains 0#32 25000).findReceiverChainKey ek =
      rs.findReceiverChainKey ek := rfl
  rw [hfeq] at hb
  cases hf : rs.findReceiverChainKey ek with
  | error _ => rw [hf] at hb; cases hb
  | ok optCk =>
    rw [hf] at hb; cases optCk with
    | none => cases hb
    | some ck0 =>
      dsimp only at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with ⟨hctrLt, hrest⟩
      cases hidx : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == ek) with
      | none => rw [hidx] at hrest; cases hrest
      | some idx =>
        rw [hidx] at hrest; dsimp only at hrest
        cases hrc : rs.receiverChains[idx]? with
        | none => rw [hrc] at hrest; cases hrest
        | some rc =>
          rw [hrc] at hrest; dsimp only at hrest
          cases hmks : rc.messageKeys with
          | nil => rw [hmks] at hrest; cases hrest
          | cons k rest =>
            rw [hmks] at hrest; simp only [Bool.and_eq_true, beq_iff_eq] at hrest
            refine ⟨fun ck _ hhit => ?_, by simp [Except.toOption]⟩
            simp only [Except.toOption, Option.some.injEq] at hhit; subst hhit
            exact ⟨hctrLt, idx, rc, k, rest, hidx, hrc, hmks, hrest.1, hrest.2⟩

private theorem sessionDataParts_ratTryDecrypt_bug20
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {remIk : IdentityKey}
    {sName rName : List (BitVec 8)} {sDev rDev : BitVec 8} {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState)
    (hcmk_hit : ∀ selfS tr, trExtract sd selfS = .ok tr →
      (∀ ck, (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) →
        bug20ConsumeMkDom sm.senderRatchetKey ck sm.counter .whisper tr.ratchet) ∧
      (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption ≠ some none)
    (hev : LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvBug20Ops
      sd sm sName sDev rName rDev tape = .ok (pt, sd'', remIk)) :
    SessionDataParts sd'' := by
  unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState at hev
  rw [show recvBug20Ops.trExtract = trExtract from rfl,
    show recvBug20Ops.consumeMkEval = bug20ConsumeMkEval from rfl] at hev
  dsimp only at hev
  rcases htr : trExtract sd _ with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev
    obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    obtain ⟨hdom_hit, hne_none⟩ := hcmk_hit _ tr htr
    rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with _ | (_ | ck0)
    · rw [hf] at hev; cases hev
    · exact absurd hf hne_none
    · rw [hf] at hev; dsimp only at hev
      obtain ⟨hctrLt, idx, rc, k, rest, hidx, hrc, hmks, hkCtr, _⟩ := hdom_hit ck0 hf
      have hmk_eq : bug20ConsumeMkEval realCrypto.F sm.senderRatchetKey ck0 sm.counter
          .whisper tr.ratchet = (.ok k, tr.ratchet) := by
        unfold bug20ConsumeMkEval
        simp only [hctrLt, ↓reduceIte, hidx, hrc, hmks, List.find?, hkCtr, beq_self_eq_true]
      rw [hmk_eq] at hev; dsimp only at hev
      rcases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
          tr.pqrState sm.pqRatchet with e | spqrOut
      · rw [hrv] at hev; cases e <;> cases hev
      · rw [hrv] at hev; dsimp only at hev
        rcases hsalt : recvKeyToSalt? spqrOut.key with _ | salt
        · rw [hsalt] at hev; cases hev
        · rw [hsalt] at hev; dsimp only at hev
          rw [show recvBug20Ops.commitSpqrState = true from rfl] at hev
          simp only [↓reduceIte] at hev; split_ifs at hev
          rcases hdec : aesCbcDecrypt CryptoGames.AES256.aes256Dec _ _ sm.ciphertext with _ | pt'
          · rw [hdec] at hev; cases hev
          · rw [hdec] at hev; injection hev with h'
            rw [← (Prod.mk.inj (Prod.mk.inj h').2).1]
            exact (sessionDataParts_of_spqrRecv_applyTr hp htight0 hr_inv0 hrv hsalt).2

private theorem cleanBobWhisper_sessionFile_eq :
    filesOf ((pqRecvInputs realPEParams bobStSkipped (wireWhisper :: cleanMsg20_0.inner) recvCoins1b).files ++
      encodeDir realPEParams cleanBobWhisperPair.1)
      (sessionFile (partyAddress .A)) = cleanBobWhisperSessBytesFast := by
  have hst1 : cleanBobWhisperPair.1.party = .B ∧ cleanBobWhisperPair.1.signed = bobStSkipped.signed ∧
      cleanBobWhisperPair.1.oneTime = [] ∧ cleanBobWhisperPair.1.kyberOneTime = [] ∧
      cleanBobWhisperPair.1.kyberLastResort = bobStSkipped.kyberLastResort ∧
      cleanBobWhisperPair.1.session.isSome = true := by
    have hmod := clean_bobStSkipped_whisper_eq
    unfold pqRecvWhisperModel at hmod
    rw [show bobStSkipped.session = some (bobSkippedTriple.1, bobSkippedTriple.2.1) from rfl,
      cleanSm20_0_eq] at hmod
    dsimp only at hmod; unfold pqxdhSessionDecryptModel at hmod
    cases hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs bobSkippedTriple.2.1.party)
        cleanSm20_0 .whisper recvCoins1b bobSkippedTriple.2.1.session with
    | mk res s =>
      rw [hdec] at hmod; cases res with
      | error e => cases e <;> cases hmod
      | ok _ =>
        dsimp only at hmod; cases hrem : s.remoteIdentity with
        | none => rw [hrem] at hmod; cases hmod
        | some _ =>
          rw [hrem] at hmod; dsimp only at hmod; split_ifs at hmod
          · cases hmod
          · injection hmod with h1; injection h1 with hpair
            rw [(congrArg Prod.fst hpair).symm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hkeys1 : ∀ f ∈ (pqRecvInputs realPEParams bobStSkipped (wireWhisper :: cleanMsg20_0.inner) recvCoins1b).files,
      FsEquiv.isCliFsKeyBool (normalizePath f.1) = true := by
    intro f hf; unfold pqRecvInputs pqInputs at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl
    · exact (FsEquiv.encodeDir_keys_valid realPEParams bobStSkipped f hf).1
    · decide
  have hkeys2 : ∀ f ∈ encodeDir realPEParams cleanBobWhisperPair.1,
      FsEquiv.isCliFsKeyBool (normalizePath f.1) = true :=
    fun f hf => (FsEquiv.encodeDir_keys_valid realPEParams cleanBobWhisperPair.1 f hf).1
  have hkeyS : FsEquiv.isCliFsKeyBool (normalizePath (sessionFile (partyAddress .A))) = true := by
    rw [FsEquiv.norm_sessionFile]; rfl
  rw [FsEquiv.filesOf_append_cliKeys hkeys1 hkeys2, FsEquiv.filesOf_eq_filesLookup hkeys2 hkeyS]
  unfold cleanBobWhisperSessBytesFast encodeDir
  rcases hst1 with ⟨hpB, hsg, hot, hkot, hklr, hsSome⟩
  rw [hpB, hsg, hot, hkot, hklr]; dsimp only [bobStSkipped, CryptoGames.Party.other]
  simp only [List.map_nil, List.append_nil, FsEquiv.filesLookup_append]
  have h1 : (normalizePath (baseKeysFile 9#32) == normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_baseKeysFile, FsEquiv.norm_sessionFile]; rfl
  have h2 : (normalizePath (lastResortKyberPreKeyFile 9#32) == normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_lastResortKyberPreKeyFile, FsEquiv.norm_sessionFile]; rfl
  have h3 : (normalizePath (signedPreKeyFile 7#32) == normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_signedPreKeyFile, FsEquiv.norm_sessionFile]; rfl
  cases hs : cleanBobWhisperPair.1.session with
  | none => rw [hs] at hsSome; cases hsSome
  | some xg => rcases xg with ⟨_, _⟩; cases cleanBobWhisperPair.1.peerId <;> simp [FsEquiv.filesLookup, h1, h2, h3]

private theorem ratchetIsSelfSend_false_of_iks {sd : ProtoSessionData} {rName sName : List (BitVec 8)}
    (hl : sd.localIdentityPublic = bobIk0.serialize) (hr : sd.remoteIdentityPublic = aliceIk0.serialize) :
    ratchetIsSelfSend sd rName sName = false := by
  unfold ratchetIsSelfSend; rw [hl, hr]
  have h1 : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey bobIk0.serialize = .ok bobIk0 :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize bobIk0
  have h2 : aliceIk0.serialize.isEmpty = false := by decide
  have h3 : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey aliceIk0.serialize = .ok aliceIk0 :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize aliceIk0
  have hne : (bobIk0 == aliceIk0) = false := by decide
  simp [h1, h2, h3, LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool, hne]

private theorem evalTryDecryptRatchetFast_remIk_eq
    {sd0 : ProtoSessionData} {x : RecordExtras}
    {g : CryptoGames.LibsignalSession.GhostState (List (BitVec 8))}
    {pt : List (BitVec 8)} {sd'' : ProtoSessionData} {remIk : IdentityKey}
    (hsd0 : sd0 = ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
    (hrip : sd0.remoteIdentityPublic = aliceIk0.serialize)
    (hr : evalTryDecryptRatchetFast RecvMutPure.createChainEvalFast bug20ConsumeMkEval
      sd0 cleanSm20_0 partyAddrsAB false (keyToBytes32 recvCoins1b) = .ok (pt, sd'', remIk)) :
    remIk = aliceIk0 := by
  unfold evalTryDecryptRatchetFast at hr
  rcases htr : trExtract sd0 false with _ | tr
  · rw [htr] at hr; cases hr
  · rw [htr] at hr; dsimp only at hr
    have hrem_eq : tr.remoteIdentityKey = aliceIk0 := by
      have hrem_tr := (cliProtocolFullLawsFor_holds.trExtract_ok x g false tr (hsd0 ▸ htr)).1
      have hrip2 : sd0.remoteIdentityPublic = tr.remoteIdentityKey.serialize := by
        rw [hsd0]; dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
        rw [hrem_tr]; rfl
      have hd := congrArg LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
        (hrip.symm.trans hrip2)
      rw [LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize,
        LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize] at hd
      exact (Except.ok.inj hd).symm
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · cases hr
      · split at hr
        · cases hr
        · cases hr
        · split at hr
          · cases hr
          · split at hr
            · cases hr
            · split at hr
              · cases hr
              · injection hr with h'
                exact (Prod.mk.inj (Prod.mk.inj h').2).2.symm.trans hrem_eq

private theorem bug20_tryDecrypt_ok :
    ∃ pt sd'' serBs,
      LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvBug20Ops
        bobSkippedSd0 cleanSm20_0 aliceAddrName aliceAddrDev bobAddrName bobAddrDev
        (keyToBytes32 recvCoins1b) = .ok (pt, sd'', aliceIk0) ∧
      sessEnc [] (some sd'') = some serBs ∧ bug20SessBytesFast = some serBs := by
  have htry_eq_fast := evalTryDecryptRatchetFast_eq (pops := recvBug20Ops) rfl createChainEvalFast_eq
    rfl rfl rfl rfl bobSkippedSd0 cleanSm20_0 aliceAddrName aliceAddrDev bobAddrName bobAddrDev
    abSendAddrs_eq_partyAddrsAB
    (evalIsSelfSend_false_of_iks bobSkippedSd0_cmk_and_ids.2.1 bobSkippedSd0_cmk_and_ids.2.2.1)
    (keyToBytes32 recvCoins1b)
  rw [show recvBug20Ops.consumeMkEval = bug20ConsumeMkEval from rfl] at htry_eq_fast
  have h2 := bug20SessBytesFast_isSome; unfold bug20SessBytesFast at h2
  cases hres : evalTryDecryptRatchetFast RecvMutPure.createChainEvalFast bug20ConsumeMkEval
      bobSkippedSd0 cleanSm20_0 partyAddrsAB false (keyToBytes32 recvCoins1b) with
  | err => rw [hres] at h2; cases h2
  | panic => rw [hres] at h2; cases h2
  | ok v =>
    rcases v with ⟨pt, sd'', remIk⟩; rw [hres] at h2; dsimp only at h2
    cases hs : sessEnc [] (some sd'') with
    | none => rw [hs] at h2; cases h2
    | some serBs =>
      have hrik : remIk = aliceIk0 := evalTryDecryptRatchetFast_remIk_eq
        (x := bobSkippedTriple.1) (g := bobSkippedTriple.2.1) rfl bobSkippedSd0_cmk_and_ids.2.2.1 hres
      subst hrik; refine ⟨pt, sd'', serBs, htry_eq_fast.symm.trans hres, hs, ?_⟩
      unfold bug20SessBytesFast; rw [hres]; exact hs

private theorem bug20_decSignal_dom
    (st : PqParty) (x : RecordExtras) (g : CryptoGames.LibsignalSession.GhostState (List (BitVec 8)))
    (sd0 : ProtoSessionData) (hparty : st.party = .B) (hsess_st : st.session = some (x, g))
    (hsd0 : sd0 = ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g))
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hlik : sd0.localIdentityPublic = bobIk0.serialize)
    (hrik : sd0.remoteIdentityPublic = aliceIk0.serialize)
    (hcmk_chk : bug20ConsumeMkCheckBool (sd0.receiverChains.filterMap protoReceiverChainDecode?)
      cleanSm20_0.senderRatchetKey cleanSm20_0.counter = true)
    (hspqr_chk : spqrRecvNoHdrDomBool sd0.pqRatchetState cleanSm20_0.pqRatchet = true)
    (hload_eq : evalLoadSession recvMutStoresSpqrOps.sessDec
      (initFsState (cliProcessInputs (pqRecvInputs realPEParams st
        (wireWhisper :: cleanMsg20_0.inner) recvCoins1b))).entries
      [] aliceAddrName aliceAddrDev = some (some ([], some sd0))) :
    let inp := pqRecvInputs realPEParams st (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    let fs0 := initFsState (cliProcessInputs inp)
    ratchetDecSignalDom realCrypto.F realPqxdhPrims.K recvBug20Ops recvMutStoresSpqrOps
      fs0.entries cleanSm20_0 aliceAddrName aliceAddrDev bobAddrName bobAddrDev
      [] [] [] (keyToBytes32 recvCoins1b) := by
  intro inp fs0
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hother : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other = partyAddress .A := by
    rw [hparty]; rfl
  have hinp_eq : inp = pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) st
      (.recv (partyAddress .A)) [] (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner) := by
    have h1 := pqRecvInputsFor_partyAddress realPEParams st (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    change pqRecvInputs realPEParams st (wireWhisper :: cleanMsg20_0.inner) recvCoins1b = _
    rw [← h1]; unfold pqRecvInputsFor; rw [hother]
  have hbody_le : cleanMsg20_0.inner.length ≤ stdinCapBytes := by
    have hcap : (wireWhisper :: cleanMsg20_0.inner).length ≤ stdinCapBytes := by decide
    simp only [List.length_cons] at hcap; omega
  have hhlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hser, hser9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds cleanSm20_0_eq
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := st) (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoins1b) (stdin := wireWhisper :: cleanMsg20_0.inner)
    hpair nil_dirs_bundle bundleFlat_nil
  obtain ⟨⟨g0, hR, _, hsess⟩, _, _⟩ := hdom'.1 x g hsess_st
  have hb := reachPqFor_session_clone_bounds hR hsess
  have inv := reachPqFor_invCli hR
  have htr_inv : ∀ selfS tr, trExtract sd0 selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState :=
    fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hhlaws.trExtract_ok x g selfS tr (hsd0 ▸ htr)
      exact ⟨⟨hrcs_tr ▸ hsess ▸ inv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr, ← hsess] at hrc_c
          exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
        hpqr_tr ▸ hsess ▸ reachPqFor_topStateTight hR⟩
  have hcmk_hit_all : ∀ selfS tr, trExtract sd0 selfS = .ok tr →
      (∀ ck mt, (tr.ratchet.findReceiverChainKey cleanSm20_0.senderRatchetKey).toOption = some (some ck) →
        bug20ConsumeMkDom cleanSm20_0.senderRatchetKey ck cleanSm20_0.counter mt tr.ratchet) ∧
      (tr.ratchet.findReceiverChainKey cleanSm20_0.senderRatchetKey).toOption ≠ some none :=
    fun _ _ htr => bug20_cmk_dom_of_checkBool (trExtract_rcs_eq htr ▸ hcmk_chk)
  refine ⟨by decide, by decide,
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
    by omega, by rw [hser]; omega, by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
    by dsimp only [fs0]; rw [hinp_eq]
       exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
    by dsimp only [fs0]; rw [hinp_eq]
       exact ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
    by decide, by decide, fun bs hg hne => by
      dsimp only [fs0] at hg; rw [hinp_eq] at hg
      have hg' : dirGetOpt (initFsState (cliProcessInputs (pqInputsFor realPEParams
          (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A)) []
          (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner)))).entries sessionsDirBytes []
          (addressTextBytes (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).name)
            (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).device)) =
          some bs := by rw [hother]; exact hg
      exact sessDeserBounded_pqInputsFor hhlaws hpair hdom' (cmd := .recv (partyAddress .A))
        (coins := keyToBytes32 recvCoins1b) (stdin := wireWhisper :: cleanMsg20_0.inner)
        nil_dirs_bundle bundleFlat_nil hg' hne, ?_⟩
  intro prev curr hls
  rw [hload_eq] at hls; injection hls with h1; injection h1 with h2
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
  refine ⟨hsd0.symm ▸ hb.1, hsd0.symm ▸ hb.2.1, hsd0.symm ▸ hb.2.2.1, trivial, trivial,
    fun pt sd'' rik hev => hhlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt_bug20
        (hsd0.symm ▸ sessionDataParts_reachPqFor hR hsess) htr_inv
        (fun s tr htr => ⟨fun ck hh => (hcmk_hit_all s tr htr).1 ck .whisper hh, (hcmk_hit_all s tr htr).2⟩) hev)),
    fun selfS tr htr => ?_⟩
  change trExtract sd0 selfS = .ok tr at htr
  obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hhlaws.trExtract_ok x g selfS tr (hsd0 ▸ htr)
  have hlen5 : tr.ratchet.receiverChains.length ≤ 5 := hrcs_tr ▸ hsess ▸ inv.receiverChains_len
  have hok_tr := chainsOk_of_rcsSeedInv (htr_inv selfS tr htr).1
  refine ⟨hsd0.symm ▸ hb.2.2.2.2.2.2.1,
    by rw [hsd0]; dsimp only [ProtoSessionData.ofSession, LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
       rw [hrem_tr]; exact LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize _,
    ⟨g.session.receiverChains, by rw [hsd0]; rfl⟩, hok_tr,
    fun hself => hmfj (hself.trans (ratchetIsSelfSend_false_of_iks hlik hrik)),
    fun rs1 ck hst => (chainsOk_of_ratEvalDhRatchetStep hok_tr hst rfl).2,
    by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
    hhlaws.trPqrValid_topStateTight _ (htr_inv selfS tr htr).2, by omega,
    fun rc_ch hrc_ch mkg hmkg => by
      rw [hrcs_tr, ← hsess] at hrc_ch; have := (inv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
    fun _ => by simp [keyToBytes32], Or.inr (spqrRecvNoHdrDom_of_bobSd hspqr_chk selfS tr htr),
    trivial, trivial, trivial, (hcmk_hit_all selfS tr htr).1,
    fun hnone => absurd hnone (hcmk_hit_all selfS tr htr).2⟩

/-- `Natural/Bug20`: certifies `cliExecPre`, `cliExecEval`, and session divergence. -/
theorem bug20_whisper_bridge :
    let inp := pqRecvInputs realPEParams bobStSkipped (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvWhisperOnlyHrmOps recvBug20Ops recvMutStoresSpqrOps
      (hrmStackMax recvBug20Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner) = .exited 0 out fs ∧
      fs (sessionFile (partyAddress .A)) ≠
        filesOf (inp.files ++ encodeDir realPEParams cleanBobWhisperPair.1)
          (sessionFile (partyAddress .A)) := by
  intro inp fs0 hops
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bobStSkipped_inSpecDomain
  have hinp_eq : inp = pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bobStSkipped
      (.recv (partyAddress .A)) [] (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner) := by
    have h1 := pqRecvInputsFor_partyAddress realPEParams bobStSkipped (wireWhisper :: cleanMsg20_0.inner) recvCoins1b
    change pqRecvInputs realPEParams bobStSkipped (wireWhisper :: cleanMsg20_0.inner) recvCoins1b = _
    rw [← h1]; rfl
  have hhlaws := cliProtocolFullLawsFor_holds
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := bobStSkipped) (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoins1b) (stdin := wireWhisper :: cleanMsg20_0.inner)
    hpair nil_dirs_bundle bundleFlat_nil
  have hstores_ev := storesEval_pqInputsFor hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoins1b) (stdin := wireWhisper :: cleanMsg20_0.inner)
    nil_dirs_bundle bundleFlat_nil
  have hload := evalLoadSession_pqInputsFor hhlaws hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoins1b) (stdin := wireWhisper :: cleanMsg20_0.inner)
    nil_dirs_bundle bundleFlat_nil
  have hload_eq : evalLoadSession recvMutStoresSpqrOps.sessDec fs0.entries [] aliceAddrName aliceAddrDev =
      some (some ([], some bobSkippedSd0)) := by
    have h1 : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries []
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).name)
        (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).device) =
        some (Option.map (fun p => ([], some (ProtoSessionData.ofSession
          (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf p.1 p.2)))) bobStSkipped.session) := by
      dsimp only [fs0]; rw [hinp_eq]; exact hload
    rw [show bobStSkipped.session = some (bobSkippedTriple.1, bobSkippedTriple.2.1) from rfl,
      show bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).name = aliceAddrName from rfl,
      show BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).device = aliceAddrDev from rfl] at h1
    dsimp only [Option.map] at h1
    rw [show ProtoSessionData.ofSession (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf
        bobSkippedTriple.1 bobSkippedTriple.2.1) = bobSkippedSd0 from rfl] at h1
    exact h1
  have hdom_dec := bug20_decSignal_dom bobStSkipped bobSkippedTriple.1 bobSkippedTriple.2.1
    bobSkippedSd0 rfl rfl rfl bobStSkipped_inSpecDomain bobSkippedSd0_cmk_and_ids.2.1
    bobSkippedSd0_cmk_and_ids.2.2.1 bobSkippedSd0_cmk_and_ids.1
    bobSkippedSd0_spqrRecvNoHdrDom_bool hload_eq
  obtain ⟨pt, sd'', serBs, htry_eq, hser_eq, hfast_eq⟩ := bug20_tryDecrypt_ok
  have hser_le : serBs.length ≤ FS_SAFE_MAX_FILESIZE := by
    have hsb : cliStoresSpqrOps.sessSerBounded [] (some sd'') :=
      ((hdom_dec.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [] (some bobSkippedSd0) hload_eq).2
        bobSkippedSd0 rfl).2.2.2.2.2.1 pt sd'' aliceIk0 htry_eq
    rw [(Option.some.inj hser_eq).symm]
    exact Nat.le_trans hsb.2.2.2.1 (by unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP FS_SAFE_MAX_FILESIZE; decide)
  have hdec_eval : ratchetDecSignalEval realCrypto.F realPqxdhPrims.K recvBug20Ops
      recvMutStoresSpqrOps fs0.entries cleanSm20_0 aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] (keyToBytes32 recvCoins1b) =
      .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)],
        [(addressTextBytes aliceAddrName aliceAddrDev, serBs)]) := by
    unfold ratchetDecSignalEval; rw [hload_eq]; dsimp only
    rw [bobSkippedSd0_cmk_and_ids.2.2.2.1, bobSkippedSd0_cmk_and_ids.2.2.2.2]
    simp only [show ((4#32 == 0#32) : Bool) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show ((4#32 != (4#8 : BitVec 8).zeroExtend 32) : Bool) = false by decide]
    rw [htry_eq]; dsimp only
    have hpeer_eq : evalPeerIdentity fs0.entries [] aliceAddrName = some (some aliceIk0) := by
      have hp1 : evalPeerIdentity fs0.entries []
          (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).name) =
          some bobStSkipped.peerId := by
        dsimp only [fs0]; rw [hinp_eq]; exact hstores_ev.2.2.2.1
      rw [show bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) bobStSkipped.party.other).name = aliceAddrName from rfl,
        show bobStSkipped.peerId = some aliceIk0 from rfl] at hp1
      exact hp1
    rw [hpeer_eq]; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show recvMutStoresSpqrOps.sessEnc = sessEnc from rfl, hser_eq]; rfl
  let stStores : StoresState :=
    { identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [],
      oneTime := [], pubDir := [],
      identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
      sessions := [(addressTextBytes aliceAddrName aliceAddrDev, serBs)] }
  have hflat : FlatTwoTierFiles (cliProcessInputs inp).files :=
    hinp_eq ▸ flatTwoTierFiles_pqInputsFor realPEParams hpair bobStSkipped
      (.recv (partyAddress .A)) bundleFlat_nil (keyToBytes32 recvCoins1b) (wireWhisper :: cleanMsg20_0.inner)
  have hst_bnd : StoresCommitBounded stStores := by
    refine ⟨rfl, rfl, rfl, by simp [stStores, totalStoresEntries],
      fun kv hkv => ?_, nofun, nofun, nofun, fun kv hkv => ?_⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨validStoreKey_validCliName (validCliAddress_of_pair hpair .A),
        by simp [PublicKey.serialize, FS_SAFE_MAX_FILESIZE]⟩
    · simp only [stStores, List.mem_singleton] at hkv; subst hkv
      exact ⟨validStoreKey_validCliAddr (validCliAddress_of_pair hpair .A), hser_le⟩
  obtain ⟨hcv, _, hfsView⟩ := commitStoresValid_and_fsView (extraDirs := [])
    (by rw [hinp_eq]; rfl) nofun hflat hst_bnd
  have hrun2 :
      cliRunDom hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
        (2#8 :: cleanMsg20_0.inner) (keyToBytes32 recvCoins1b) =
        (LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead fs0.entries [] [] addressFileBytes ∧
          ∀ sm, SignalMessage.tryFrom protoSignalCodec cleanMsg20_0.inner = .ok sm →
            hops.decSignalDom fs0.entries sm aliceAddrName aliceAddrDev
              bobAddrName bobAddrDev [] [] [] (keyToBytes32 recvCoins1b)) ∧
      cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
        (2#8 :: cleanMsg20_0.inner) (keyToBytes32 recvCoins1b) =
        (match SignalMessage.tryFrom protoSignalCodec cleanMsg20_0.inner with
         | .error _ => .err
         | .ok sm =>
           match hops.decSignalEval fs0.entries sm aliceAddrName aliceAddrDev
               bobAddrName bobAddrDev [] [] [] (keyToBytes32 recvCoins1b) with
           | .panic => .panic | .err => .err
           | .ok (pt', c1, c2, c3) =>
             .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 }, pt')) := by
    have hown : resolveOwnAddress? fs0.entries [] = some (bobAddrName, bobAddrDev) := by
      dsimp only [fs0]; rw [hinp_eq]; simpa [addrOfParty, bobAddrName, bobAddrDev, bobStSkipped] using hstores_ev.1
    unfold cliRunDom cliRunEval; rw [hown]; exact ⟨rfl, rfl⟩
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    (.recv (partyAddress .A)) (partyAddress .A) fs0 (keyToBytes32 recvCoins1b)
    (wireWhisper :: cleanMsg20_0.inner) (validCliAddress_of_pair hpair .A) rfl (by decide)
    (by dsimp only [cmdWithinStdinCap]; exact decide_eq_true (by decide : (wireWhisper :: cleanMsg20_0.inner).length ≤ stdinCapBytes))
    (by simp [cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
        change cliRunDom hops fs0.entries (.recv aliceAddrName aliceAddrDev) {} (2#8 :: cleanMsg20_0.inner) (keyToBytes32 recvCoins1b)
        rw [hrun2.1]; refine ⟨by dsimp only [fs0]; rw [hinp_eq]; exact hdvr.1 [] nofun, fun sm htf => ?_⟩
        rw [cleanSm20_0_eq] at htf; injection htf with h'; subst h'; exact hdom_dec)
    (by intro st' out hok
        dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok
        change cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {} (2#8 :: cleanMsg20_0.inner) (keyToBytes32 recvCoins1b) = _ at hok
        rw [hrun2.2, cleanSm20_0_eq] at hok; dsimp only [hops, recvWhisperOnlyHrmOps] at hok
        rw [hdec_eval] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcv)
  refine ⟨hpre, pt, fsView { fs0 with entries := commitStoresEntries fs0.entries stStores }, ?_, ?_⟩
  · rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
    change (match cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
        (2#8 :: cleanMsg20_0.inner) (keyToBytes32 recvCoins1b) with
      | .panic => Outcome.aborted | .err => .exited 1 [] (fsView fs0)
      | .ok (st', out) => .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' })) = _
    rw [hrun2.2, cleanSm20_0_eq]; dsimp only [hops, recvWhisperOnlyHrmOps]; rw [hdec_eval]
  · change fsView ({ fs0 with entries := commitStoresEntries fs0.entries stStores })
        (sessionFile (partyAddress .A)) ≠ _
    rw [hfsView, cleanBobWhisper_sessionFile_eq]
    have hfs_at : filesOf ((cliProcessInputs inp).files ++ storesChangesToFiles stStores)
        (sessionFile (partyAddress .A)) = some serBs := by
      have hpeerA : ValidCliAddress (partyAddress .A) := validCliAddress_of_pair hpair .A
      obtain ⟨vd_id, vd_se, _, _, _, _, _⟩ := validComp_storeDirs
      have hn_id : normalizePath (cStringOfBytes (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
          LibsignalBinary.Proofs.Cli.StoresDefs.identitiesDirBytes aliceAddrName)) =
          ["identities", (partyAddress .A).name] := by
        show normalizePath (cStringOfBytes (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes _ _)) = _
        rw [cStringOfBytes_pathBytes, cStringOfBytes_static.2.2.2.2.1,
          show aliceAddrName = bytesOfString (partyAddress .A).name from rfl,
          cStringOfBytes_validCliName hpeerA]
        exact normalizePath_pair vd_id (validComp_validCliName_mb hpeerA)
      have hn_se : normalizePath (cStringOfBytes (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
          LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
          (addressTextBytes aliceAddrName aliceAddrDev))) = ["sessions", (partyAddress .A).text] := by
        show normalizePath (cStringOfBytes (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes _ _)) = _
        rw [show aliceAddrName = bytesOfString (partyAddress .A).name from rfl,
          show aliceAddrDev = BitVec.ofNat 8 (partyAddress .A).device from rfl,
          addressTextBytes_validCliAddress hpeerA, cStringOfBytes_pathBytes, cStringOfBytes_static.2.2.2.2.2.1,
          cStringOfBytes_validCliAddress hpeerA]
        exact normalizePath_pair vd_se (validComp_validCliAddressText_mb hpeerA)
      have hkeysA : ∀ f ∈ (cliProcessInputs inp).files, FsEquiv.isCliFsKeyBool (normalizePath f.1) = true := by
        intro f hf; change f ∈ inp.files at hf; unfold inp pqRecvInputs pqInputs at hf
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with hf | rfl
        · exact (FsEquiv.encodeDir_keys_valid realPEParams bobStSkipped f hf).1
        · decide
      have hkeysB : ∀ f ∈ storesChangesToFiles stStores, FsEquiv.isCliFsKeyBool (normalizePath f.1) = true := by
        intro f hf; unfold storesChangesToFiles dirChangesToFiles at hf; dsimp only [stStores] at hf
        simp only [List.map_nil, List.nil_append, List.append_nil, List.map_cons,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> [rw [hn_id]; rw [hn_se]] <;> rfl
      rw [FsEquiv.filesOf_append_cliKeys hkeysA hkeysB,
        FsEquiv.filesOf_eq_filesLookup hkeysB (by rw [FsEquiv.norm_sessionFile]; rfl)]
      unfold storesChangesToFiles dirChangesToFiles; dsimp only [stStores]
      simp only [List.map_nil, List.nil_append, List.append_nil, List.map_cons, FsEquiv.filesLookup_append,
        FsEquiv.filesLookup, hn_se, FsEquiv.norm_sessionFile, beq_self_eq_true, ↓reduceIte]
    rw [hfs_at]; have hne := bug20SessBytesFast_ne_clean; rw [hfast_eq] at hne
    intro heq; rw [heq] at hne; simp at hne

end BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec
