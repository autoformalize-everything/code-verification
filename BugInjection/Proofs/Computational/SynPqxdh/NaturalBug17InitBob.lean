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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import GeneratedLean.ProtocolAtoms
import BugInjection.Proofs.Computational.SynPqxdh.InitBobKit

/-!
# `Natural/Bug17` `ratchet::initialize_bob_session` with `min_version = V0` (`SynPqxdh.NaturalBug17InitBob`)

Proves the terminating `AbiCallOk` contract for `Natural/Bug17`'s `initialize_bob_session`
(whose machine code is byte-identical to clean `Protocol.initialize_bob_sessionAtom` while
`.rodata.cst16.off470` flips `min_version` from `Version::V1` (`1#32`) to `Version::V0` (`0#32`)),
plus the `.gib2` `spqr::initial_state` contract on `natBug17SpqrParams` (`0-sorry`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey
)
open CryptoVerification.LibsignalSpqrV1 (
  Params initialState libsignalSpqrParams spqrDeps
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolSessionCtx protocolSessionCtx_to_core spqrInitialStateSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SpqrRawParamsOwn)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym
  pqxdhBobPreDecapsOk pqxdhAcceptEval pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom pqxdhAcceptSpec
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec
)
open LibsignalBinary.Proofs.Spqr.Defs (ParamsOwn SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SpqrMaxLogOffCtx initPqRatchetState
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full nonProtocol_to_runtime
  nonProtocol_to_spqrFull nonProtocol_to_spqrExtRo nonProtocol_to_memcpy
  cli_memcpy_uninit_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit (
  spqrInitialStateNoNullSpec spqr_initial_state_noNull_sym_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cliGib2_heap_le_max cliSpqrKdfAuthExtDeps
  cli_poly_encoder_into_pb_gib2_ok cli_poly_decoder_into_pb_gib2_ok
  unpooledEncIntoPbPhys unpooledEncIntoPbSlots
  unpooledDecIntoPbPhys unpooledDecIntoPbSlots
)
open LibsignalBinary.Generated.Protocol (
  cst16_off470AtomId cst16_off490Atom cst16_off490AtomId
)
open BugInjection.Proofs.Computational.SynPqxdh.InitBobKit (
  abiCallOk_pqxdhAccept_noPre_to_gen initialize_bob_session_gen_ok
)

/-! ## 1. Mutated `.rodata` Constant & V0-Downgradeable Bob SPQR Params -/

/-- Mutated `16`-byte `.rodata.cst16.off470` in `Natural/Bug17`:
`maxOooKeys = 2000`, `direction = 1 (B2A)`, `version = 1 (V1)`, `minVersion = 0 (V0)`. -/
@[expose] def natBug17Cst470Bytes : List (BitVec 8) :=
  leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 0#32))

/-- Mutated Bob SPQR parameters in `Natural/Bug17`: `minVersion := .v0`. -/
@[expose] def natBug17SpqrParams (unauth : Bool) (authKey : List (BitVec 8)) : Params :=
  { libsignalSpqrParams unauth .b2a (bytesToKey32 authKey) with minVersion := .v0 }

/-- Mutated Bob initial SPQR state bytes (`minVersion = V0`). -/
@[expose] noncomputable def natBug17SpqrInitB2A (unauth : Bool) (authKey : List (BitVec 8)) :
    List (BitVec 8) :=
  match initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (natBug17SpqrParams unauth authKey) with
  | .ok st => st
  | .error _ => []

theorem natBug17SpqrInitB2A_initialState_ok (unauth : Bool) (authKey : List (BitVec 8)) :
    initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (natBug17SpqrParams unauth authKey) =
      .ok (natBug17SpqrInitB2A unauth authKey) := by
  have hinit : ∃ v1pb, (spqrDeps realCrypto.F realPqxdhPrims.K).initV1Inner .b2a
      (keyToBytes32 (bytesToKey32 authKey)) = .ok v1pb := by
    unfold spqrDeps CryptoVerification.LibsignalSpqrV1.States.init_b
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.new
      CryptoVerification.LibsignalSpqrV1.spqrAuthApi
      CryptoVerification.LibsignalSpqrV1.spqrPolyApi
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.new
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.newWithPolyCount
    exact ⟨_, rfl⟩
  obtain ⟨v1pb, hv1⟩ := hinit
  have hok : ∃ st, initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (natBug17SpqrParams unauth authKey) = .ok st := by
    unfold initialState natBug17SpqrParams libsignalSpqrParams
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
      CryptoVerification.LibsignalSpqrV1.initInner
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic
    dsimp only
    rw [hv1]
    exact ⟨_, rfl⟩
  obtain ⟨st, hok⟩ := hok
  unfold natBug17SpqrInitB2A
  rw [hok]

/-- `spqr::initial_state` spec for `Natural/Bug17`'s Bob params (`minVer = 0#32`). -/
@[expose] def spqrInitialStateB2AV0CallSpec
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed physBudget slotsBudget : Nat)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ⌜rb.x0 = paramsPtr ∧ rb.x8 = sretPtr ∧ authKey.length = 32 ∧
      paramsPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      physBudget ≤ physAvail ∧ slotsBudget ≤ slotsAvail⌝ ∗
    SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
      maxJump 2000#32 1#32 1#32 0#32 ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physBudget ≤ physAfter ∧ slotsAvail - slotsBudget ≤ slotsAfter⌝ ∗
      SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
        maxJump 2000#32 1#32 1#32 0#32 ∗
      ptsToU64 sretPtr .full 0#64 ∗
      RustVecU8Own block (sretPtr + 8#64) .full (spqrInitB2A unauth authKey) ∗
      heap physAfter slotsAfter

/-! ## 2. `.gib2` Discharge of `spqrInitialStateB2AV0CallSpec` -/

private theorem mallocPhysCost_tiny {req : Nat} (h : req ≤ 19797) :
    mallocPhysCost req = 131072 + 48 * req := by
  unfold mallocPhysCost MMAP_THRESHOLD
  simp only [show req < 131052 by omega, ↓reduceIte]
  exact Nat.min_eq_right (by omega)

private theorem optAllocPhysCost_le_tiny {req cap : Nat} (h : req ≤ cap) (hc : cap ≤ 19797) :
    LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocPhysCost req ≤ 131072 + 48 * cap := by
  unfold LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocPhysCost
  split <;> [omega; (rw [mallocPhysCost_tiny (by omega)]; omega)]

private theorem optAllocSlotsCost_le_32 (req : Nat) :
    LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost req ≤ 32 := by
  unfold LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost mallocSlotsCost
  split <;> [omega; (split <;> omega)]

private theorem spqrRawParamsOwn_eq_paramsOwn_b2a_v0
    (ptr authKeyPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (hlen : authKey.length = 32) :
    SpqrRawParamsOwn ptr authKeyPtr dqParams dqKey authKey
      (if unauth then 0xffffffff#32 else 25000#32) 2000#32 1#32 1#32 0#32 =
    ParamsOwn ptr authKeyPtr dqParams dqKey (natBug17SpqrParams unauth authKey) := by
  unfold SpqrRawParamsOwn ParamsOwn natBug17SpqrParams libsignalSpqrParams
    CryptoVerification.LibsignalSpqrV1.libsignalChainParams
    CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
    CryptoVerification.LibsignalSpqrV1.Direction.toI32
    CryptoVerification.LibsignalSpqrV1.Version.toI32
  dsimp only
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv.keyToBytes32_bytesToKey32
    hlen]
  cases unauth <;> rfl

private def natBug17SpqrInitApiDeps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    LibsignalBinary.Proofs.Spqr.InitApiDefs.SpqrInitApiDeps realCrypto.F onExit pl ctx m :=
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
  let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
  let hrt_ctx := nonProtocol_to_runtime hstat
  let hspqr := nonProtocol_to_spqrFull hstat
  let updSN := 1392 + m.mallocStackNeed + 4928 + 208 + m.freeStackNeed
  let encSN := 224 + max m.mallocStackNeed (32 + m.freeStackNeed)
  let decSN := 160 + max m.mallocStackNeed (32 + m.freeStackNeed)
  { allocSN := m.mallocStackNeed
    authNewSN := 96 + Nat.max 4928 (Nat.max updSN m.freeStackNeed)
    intoPbSN := LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbStackNeed
      encSN decSN m.mallocStackNeed m.freeStackNeed
    encSN := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeStackNeed
      m.mallocStackNeed
    dropPqSN := 96 + m.freeStackNeed
    authNewPhys := LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewPhysNeed
    authNewSlots := LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewSlotsNeed
    intoPbPhys := LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbPhysNeed
      unpooledEncIntoPbPhys unpooledDecIntoPbPhys
    intoPbSlots := LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed
      unpooledEncIntoPbSlots unpooledDecIntoPbSlots
    encPhys := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
    encSlots := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeSlotsNeed
    shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
    alloc_ok := fun pa sa => hrt.rust_alloc_ok m pa sa hrt_ctx hm
    memcpy_ok := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hstat
    auth_new_ok := fun outP vecP rk pa sa ho1 ho2 ho3 hv1 hv2 hv3 =>
      (LibsignalBinary.Proofs.Spqr.Top.spqr_full_satisfies hfull.spqrFull).auth_new_for_init_ok
        outP vecP rk pa sa hspqr (nonProtocol_to_spqrExtRo hstat)
        (cliSpqrKdfAuthExtDeps hfull hrt i Q sp0 γ hstat hm)
        (fun p s => Entails.trans (cliGib2_heap_le_max hfull i Q sp0 γ p s) (by
          rw [← AtomSep.sepConj_emp ⌜p ≤ MAX_MALLOC_REQ⌝,
              ← AtomSep.sepConj_emp ⌜p ≤ VerifiedLibraries.Mallocng.Pure.MAX_HEAP_PHYS_INIT⌝]
          exact pure_sepConj_elim_left fun hp =>
            pure_sepConj_intro_left (Nat.le_trans hp (by decide)) Entails.rfl))
        (Nat.le_refl updSN) (Nat.le_refl _) ho1 ho2 ho3 hv1 hv2 hv3
    states_into_pb_ok := fun selfP sretP st pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a2.states_into_pb_heapMax_ok m hfull.spqrFull hspqr
        unpooledEncIntoPbPhys unpooledEncIntoPbSlots unpooledDecIntoPbPhys unpooledDecIntoPbSlots
        encSN decSN m.mallocStackNeed m.freeStackNeed
        (cli_memcpy_uninit_of_nonProtocol hfull hstat .full) (hrt.rust_no_alloc_shim_ok hrt_ctx)
        (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
        (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm)
        (fun oP sP enc a s _ _ _ _ =>
          cli_poly_encoder_into_pb_gib2_ok hfull hrt i Q sp0 γ hstat hm oP sP enc a s)
        (fun oP sP dec a s _ _ _ _ =>
          cli_poly_decoder_into_pb_gib2_ok hfull hrt i Q sp0 γ hstat hm oP sP dec a s)
        (cliGib2_heap_le_max hfull i Q sp0 γ) selfP sretP st pa sa
    encode_to_vec_ok := fun outP selfP dq st pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.Top.pq_ratchet_encode_to_vec_heapMax_ok m hfull.spqrFull
        m.mallocStackNeed hspqr (nonProtocol_to_memcpy hstat)
        (hrt.rust_no_alloc_shim_ok hrt_ctx) (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
        (cliGib2_heap_le_max hfull i Q sp0 γ) outP selfP dq st pa sa
    drop_pq_state_ok := fun ptr st pa sa _ _ =>
      (LibsignalBinary.Proofs.Spqr.Top.spqr_full_satisfies hfull.spqrFull).drop_pq_ratchet_state_pb_ok
        m ptr st pa sa m.freeStackNeed hspqr
        (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm) }

/-- `.gib2` `spqr::initial_state` contract for `Natural/Bug17`'s `minVersion = V0` Bob params. -/
theorem natBug17_spqr_initial_state_b2a_v0_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateB2AV0CallSpec natBug17SpqrInitB2A m.Heap m.Block
        (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
        paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail) := by
  intro onExit m rb cap hsp hneed
  refine AtomSep.Reaches.assert_pure (φ := authKey.length = 32)
    (by dsimp only [spqrInitialStateB2AV0CallSpec]; sep_frame) fun hlen32 => ?_
  let params := natBug17SpqrParams unauth authKey
  let deps := natBug17SpqrInitApiDeps hfull hrt i Q sp0 γ hstat hm
  have hlen_p : params.authKey.length = 32 := by
    simp [params, natBug17SpqrParams, libsignalSpqrParams, keyToBytes32]
  have hres : LibsignalBinary.Proofs.Spqr.StatesRecvDefs.initialStateRes
      realCrypto.F realPqxdhPrims.K params = .ok (natBug17SpqrInitB2A unauth authKey) := by
    unfold LibsignalBinary.Proofs.Spqr.StatesRecvDefs.initialStateRes
    rw [natBug17SpqrInitB2A_initialState_ok unauth authKey]
  have hstk : LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStateStackNeed
      deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN ≤
      65536 + Nat.max m.mallocStackNeed m.reallocStackNeed := by
    have ⟨hms, hfs, hrs⟩ : m.mallocStackNeed = 4880 ∧ m.freeStackNeed = 1680 ∧
        m.reallocStackNeed = 4960 := ⟨rfl, rfl, rfl⟩
    dsimp only [deps, natBug17SpqrInitApiDeps]
    rw [hms, hfs, hrs]; decide
  have hbud :
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStatePhysNeed
        realCrypto.F realPqxdhPrims.K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤
        1572864 ∧
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStateSlotsNeed
        realCrypto.F realPqxdhPrims.K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤
        384 := by
    have hver : params.version = .v1 := rfl
    have hdir : params.direction = .b2a := rfl
    dsimp only [deps, natBug17SpqrInitApiDeps,
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStatePhysNeed,
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initialStateSlotsNeed]
    rw [hver]
    dsimp only [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerPhysNeed,
      LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerSlotsNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewPhysNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthDefs.authNewSlotsNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthUpdate.authUpdatePhysNeed,
      LibsignalBinary.Proofs.Spqr.KdfAuthUpdate.authUpdateSlotsNeed]
    simp only [show 32 + params.authKey.length ≤ MAX_MALLOC_REQ by
      unfold MAX_MALLOC_REQ; omega, ↓reduceIte]
    have hp_cl : LibsignalBinary.Proofs.Spqr.InitApiDefs.optAllocPhysCost params.authKey.length ≤
        131072 + 48 * 32 := optAllocPhysCost_le_tiny (by omega) (by omega)
    have hp_ak32 := optAllocPhysCost_le_tiny (req := 32 + params.authKey.length)
      (cap := 64) (by omega) (by omega)
    have hp_into : LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbPhysNeed
        unpooledEncIntoPbPhys unpooledDecIntoPbPhys
        (LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState
          realCrypto.F params.direction params.authKey) ≤ 149504 := by
      rw [hdir]
      simp only [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState,
        LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbPhysNeed]
      decide
    have hs_into : LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed
        unpooledEncIntoPbSlots unpooledDecIntoPbSlots
        (LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState
          realCrypto.F params.direction params.authKey) ≤ 32 := by
      rw [hdir]
      simp only [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState,
        LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed]
      decide
    have henc_len : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params)).length ≤ 1208 := by
      have hinner_le := CryptoVerification.SpqrV1.Top.StateSize.initInner_spqrDeps_raw_le
        (F := realCrypto.F) (K := realPqxdhPrims.K) (v := .v1)
        (dir := .b2a) (authKey := params.authKey)
        (inner? := some (LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerInitState
          realCrypto.F .b2a params.authKey).into_pb) rfl
      have hlen_e := CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_le_rawPqState
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params)
      have hraw : CryptoVerification.SpqrV1.Top.StateSize.rawPqState
          (initPqRatchetState realCrypto.F realPqxdhPrims.K params) =
          params.authKey.length + 0 +
          CryptoVerification.SpqrV1.Top.StateSize.optRaw
            CryptoVerification.SpqrV1.Top.StateSize.rawPqInner
            (LibsignalBinary.Proofs.Spqr.StatesRecvDefs.initInnerPbVal
              realCrypto.F realPqxdhPrims.K .v1 .b2a params.authKey) := rfl
      rw [LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerPbVal_v1] at hraw
      simp only [Option.map] at hinner_le; omega
    have hp_enc : LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params) ≤ 131072 + 48 * 1208 := by
      unfold LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
      split <;> [omega; (rw [mallocPhysCost_tiny (by omega)]; omega)]
    have hs_enc := LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeSlotsNeed_le_32
      (initPqRatchetState realCrypto.F realPqxdhPrims.K params)
    have ⟨hs_cl, hs_ak32⟩ :
        LibsignalBinary.Proofs.Spqr.InitApiDefs.optAllocSlotsCost params.authKey.length ≤ 32 ∧
        LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost (32 + params.authKey.length) ≤ 32 :=
      ⟨optAllocSlotsCost_le_32 _, optAllocSlotsCost_le_32 _⟩
    have ⟨ep32, ep53, ep64, es32, es53, es64⟩ :
        mallocPhysCost 32 = 132608 ∧ mallocPhysCost 53 = 133616 ∧ mallocPhysCost 64 = 134144 ∧
        mallocSlotsCost 32 = 32 ∧ mallocSlotsCost 53 = 32 ∧ mallocSlotsCost 64 = 32 := by decide
    exact ⟨by rw [ep32, ep53, ep64]; omega, by rw [es32, es53, es64]; omega⟩
  have hcore := spqr_initial_state_noNull_sym_ok realCrypto.F realPqxdhPrims.K m deps
    paramsPtr authKeyPtr sretPtr dqParams dqKey params emp physAvail slotsAvail
    hfull.spqrFull.initApi
    (Entails.trans (nonProtocol_to_spqrFull hstat) (by extract_loaded_ctx))
    hlog (Or.inl (by unfold MAX_MALLOC_REQ; omega))
  refine LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq
    (spec' := spqrInitialStateB2AV0CallSpec natBug17SpqrInitB2A m.Heap m.Block
      (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
      paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail)
    hcore hstk
    (fun _ => by
      dsimp only [spqrInitialStateB2AV0CallSpec, spqrInitialStateNoNullSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx8, _, _, hs_al, hs_bnd, hpa, hsa⟩ => ?_
      rw [spqrRawParamsOwn_eq_paramsOwn_b2a_v0 _ _ _ _ unauth authKey hlen32]
      exact pure_sepConj_intro_left
        ⟨hx0, hx8, hs_al, hs_bnd, by rw [hlen_p]; decide,
         Nat.le_trans hbud.1 hpa, Nat.le_trans hbud.2 hsa⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [spqrInitialStateB2AV0CallSpec, spqrInitialStateNoNullSpec]
      rw [hres]
      dsimp only [LibsignalBinary.Proofs.Spqr.Defs.ByteVecResultOwn]
      have hvec_eq : SpqrByteVecOwn m.Block (sretPtr + 8#64) .full
            (natBug17SpqrInitB2A unauth authKey) =
          RustVecU8Own m.Block (sretPtr + 8#64) .full (natBug17SpqrInitB2A unauth authKey) := rfl
      rw [hvec_eq, spqrRawParamsOwn_eq_paramsOwn_b2a_v0 _ _ _ _ unauth authKey hlen32]
      refine sepExists_mono fun pa' => sepExists_mono fun sa' =>
        pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ =>
          pure_sepConj_intro_left
            ⟨Nat.le_trans (Nat.sub_le_sub_left hbud.1 physAvail) hpa',
             Nat.le_trans (Nat.sub_le_sub_left hbud.2 slotsAvail) hsa'⟩ ?_
      rw [sepConj_assoc, sepConj_assoc, AtomSep.sepConj_emp]
      exact pure_sepConj_elim_left fun _ => by dsimp only [params]; sep_perm)
    rb cap hsp hneed


/-! ## 3. `initialize_bob_session` Contract with `minVer = 0#32` -/

/-- Terminating `AbiCallOk` contract for `Natural/Bug17`'s `ratchet::initialize_bob_session`
(`minVersion = V0`, `rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`). -/
theorem natBug17_initialize_bob_session_of_ctx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl)
    (hro470 : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded natBug17Cst470Bytes)
    (hro490 : ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr_v0 : ∀ pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa,
      AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
        (spqrInitialStateB2AV0CallSpec spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa))
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop := fun _ _ _ _ _ _ _ => True) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
        (pqxdhBobEval F kyberDecaps spqrInitB2A)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed bobPre) :=
  initialize_bob_session_gen_ok pqxdhBobPreDecapsOk (pqxdhAcceptEval F kyberDecaps)
    spqrInitB2A natBug17Cst470Bytes 0#32 m
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail physNeed slotsNeed stackNeed
    acceptPhysNeed acceptSlotsNeed acceptStackNeed
    hpl rt hcore (hsess.trans protocolSessionCtx_to_core) hdrop
    hcode hro470 hro490 rfl hrt hm hspqr_v0 bobPre
    (fun sretAccPtr => abiCallOk_pqxdhAccept_noPre_to_gen bobPre (haccept_ok sretAccPtr))
    hpn hsln hsn

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob
