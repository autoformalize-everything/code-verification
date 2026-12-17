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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import GeneratedLean.VDec.ProtoInitBobSessionDecomp

/-!
# Shared Parameterized `ratchet::initialize_bob_session` Kit (`Common.InitBobKit`)

Image-free VDec verification of clean `libsignal_protocol::ratchet::initialize_bob_session`
(`GeneratedLean.VDec.ProtoInitBobSessionDecomp`) parameterized by:
- an arbitrary `<Pqxdh as Handshake>::accept` contract (`preDecapsOk`, `acceptEval`, `bobPre`), and
- an arbitrary `.rodata.cst16.off470` payload + SPQR `min_version` word (`1#32` or `0#32`).

Shared across `Bug09/InitBob`, `PrekeyReject/Bug05InitBob`, and `SynPqxdh/NaturalBug17InitBob`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.InitBobKit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolSessionCoreCtx ro_alias_cst16_off480 spqrInitialStateSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolInitBobSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt KeyPairAt
  IdentityKeyPairAt ChainKeyAt OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  VecProtoChainOwn SessionStructureOwn SignalProtocolErrorOwn SignalProtocolErrorValOwn
  ProtoChainData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SpqrRawParamsOwn spqrInitialStateB2ACallSpec ProtocolExtSpqr
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (sessionStateWithSenderChainSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec public_key_serialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (reloc_speVal_and_ne_neg2)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  protoSessionNew sessionStateNewPhysNeed sessionStateNewSlotsNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym
  HandshakeKeysAt RecipientParamsOwn SessionStructureResultOwn
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom PqxdhAcceptResultOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec
)
open LibsignalBinary.Generated.Protocol (
  cst16_off470Atom cst16_off470AtomId
  cst16_off480Atom cst16_off480AtomId cst16_off490Atom cst16_off490AtomId
)
open GeneratedLean.VDec.ProtoInitBobSessionDecomp (
  protoInitBobSessionMachCFG protoInitBobSessionHints protoInitBobSessionIR
  protoInitBobSession_ir_0 protoInitBobSession_ir_1 protoInitBobSession_ir_2
  protoInitBobSession_ir_4 protoInitBobSession_ir_5 protoInitBobSession_ir_6
  protoInitBobSession_decompiled protoInitBobSession_all64 protoInitBobSession_noVen
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList abiCallSpec abiCallSpecSret abiCallPostSret abiCallOk_conseq_bupd_ctx
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  calleeEntryOk_falsePre irFnOkWith_abiSret2
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Parameterized Evaluators & `AbiSpec` Definitions -/

/-- Pure `ratchet::initialize_bob_session` evaluator parameterized by `acceptEval`. -/
@[expose] def pqxdhBobEvalWith
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

/-- Parameterized `<Pqxdh as Handshake>::accept` `AbiSpec` with optional `bobPre`. -/
@[expose] def pqxdhAcceptSpecGen
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      (preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      bobPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn block sretPtr .full
        (acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

/-- `<Pqxdh as Handshake>::accept` `AbiSpec` without `bobPre` (`rfl`-equal to
`pqxdhAcceptSpec` and `Bug09.PqxdhAccept.pqxdhAcceptSpecWith`). -/
@[expose] def pqxdhAcceptSpecNoPre
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      (preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn block sretPtr .full
        (acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

/-- Lift a `noPre` `Pqxdh::accept` contract to `pqxdhAcceptSpecGen` for any `bobPre`. -/
theorem abiCallOk_pqxdhAccept_noPre_to_gen {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp}
    {preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool}
    {acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {sretPtr paramsPtr ctBoxPtr : BitVec 64} {dqP dqCt : Dfrac}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkPub kpkSec ctBs : List (BitVec 8)}
    {ourOpkKp : Option KeyPair} {selfSess : Bool}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit addr ctx
      (pqxdhAcceptSpecNoPre preDecapsOk acceptEval heap block sretPtr paramsPtr ctBoxPtr
        dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail physNeed slotsNeed stackNeed)) :
    AbiCallOk onExit addr ctx
      (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre heap block sretPtr paramsPtr ctBoxPtr
        dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  LibsignalBinary.Proofs.Protocol.PoolAlloc4d.abiCallOk_conseq hok (Nat.le_refl _)
    (fun _ => by
      dsimp only [pqxdhAcceptSpecGen, pqxdhAcceptSpecNoPre]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, _, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

/-- `spqr::initial_state` B2A `AbiSpec` parameterized by `minVer` (`1#32` or `0#32`). -/
@[expose] def spqrInitialStateB2AVerCallSpec (minVer : BitVec 32)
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
      maxJump 2000#32 1#32 1#32 minVer ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physBudget ≤ physAfter ∧ slotsAvail - slotsBudget ≤ slotsAfter⌝ ∗
      SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
        maxJump 2000#32 1#32 1#32 minVer ∗
      ptsToU64 sretPtr .full 0#64 ∗
      RustVecU8Own block (sretPtr + 8#64) .full (spqrInitB2A unauth authKey) ∗
      heap physAfter slotsAfter

/-! ## 2. Separation-Logic Packing & Frame-Cleanup Helpers -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem hq_idem (w : BitVec 128) : word128OfBytesLE (leBytes128 w) 0 = w := by simp

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact ptsTo_uninit_of_full p bs

private theorem u128_uninit (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_to_uninit (AtomSep.Pure.leBytes128_length w)

private theorem u32_uninit (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 :=
  ptsTo_to_uninit (AtomSep.Pure.leBytes32_length w)

private theorem split32_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by
        simp [AtomSep.Pure.leBytes128_length]]

private theorem split48_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have c0 : leBytes128 (word128OfBytesLE bs 0) = (bs.drop 0).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have c1 : leBytes128 (word128OfBytesLE bs 16) = (bs.drop 16).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have c2 : leBytes128 (word128OfBytesLE bs 32) = (bs.drop 32).take 16 :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hcat : leBytes128 (word128OfBytesLE bs 0) ++
      (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) = bs := by
    rw [c0, c1, c2, List.drop_zero,
        List.take_of_length_le (show (bs.drop 32).length ≤ 16 by simp [h]),
        show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [← hcat]
  rw [ptsTo_append (by simp),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp,
      ptsTo_append (by simp),
      show (leBytes128 (word128OfBytesLE bs 16)).length = 16 by simp]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_spqr_params_gen {ro470Bytes : List (BitVec 8)} {spqrMinVer : BitVec 32}
    (h470 : ro470Bytes =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 spqrMinVer)))
    (p authPtr : BitVec 64) (pqrKey pad4 : List (BitVec 8))
    (maxJump : BitVec 32) (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (haNe : authPtr ≠ 0#64) (haBnd : authPtr.toNat + 32 ≤ 2 ^ 64)
    (hpqr32 : pqrKey.length = 32) :
    (ptsToU64 p .full authPtr ∗
      ptsToU64 (p + 8#64) .full (BitVec.zeroExtend 64 (32#32 : BitVec 32)) ∗
      ptsToU32 (p + 16#64) .full maxJump ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE ro470Bytes 0)) ∗
      ptsTo (p + 36#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 spqrMinVer := by
  have hro_len : ro470Bytes.length = 16 := by rw [h470]; simp
  have h470_128 : leBytes128 (word128OfBytesLE ro470Bytes 0) =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 spqrMinVer)) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega), h470]
  have hw32 : BitVec.zeroExtend 64 (32#32 : BitVec 32) = BitVec.ofNat 64 pqrKey.length := by
    rw [hpqr32]; rfl
  rw [h470_128, hw32,
      ptsTo_append (by simp), show (leBytes32 2000#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp]
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hp, hpad4, haNe, by omega, by omega⟩, emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem forget_spqr_params_gen (spqrMinVer : BitVec 32)
    (p authPtr : BitVec 64) (pqrKey : List (BitVec 8))
    (maxJump : BitVec 32) (hpqr32 : pqrKey.length = 32) :
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 spqrMinVer ⊢
      |==> (ptsToUninit p 40 ∗ ptsToUninit authPtr 32) := by
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  apply AtomSep.sepExists_elim; intro pad4
  apply AtomSep.pure_sepConj_elim_left; intro ⟨_, hpad4, _, _, _⟩
  sep_rw [ptsTo_uninit_of_full p (leBytes64 authPtr),
          ptsTo_uninit_of_full (p + 8#64) (leBytes64 (BitVec.ofNat 64 pqrKey.length)),
          ptsTo_uninit_of_full (p + 0x10#64) (leBytes32 maxJump),
          ptsTo_uninit_of_full (p + 0x14#64) (leBytes32 2000#32),
          ptsTo_uninit_of_full (p + 0x18#64) (leBytes32 1#32),
          ptsTo_uninit_of_full (p + 0x1c#64) (leBytes32 1#32),
          ptsTo_uninit_of_full (p + 0x20#64) (leBytes32 spqrMinVer),
          ptsTo_to_uninit (p := p + 0x24#64) (n := 4) hpad4,
          ptsTo_to_uninit (p := authPtr) (n := 32) hpqr32]
  simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
  have hm : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 4 ∗
      ptsToUninit (p + 0x14#64) 4 ∗ ptsToUninit (p + 0x18#64) 4 ∗
      ptsToUninit (p + 0x1c#64) 4 ∗ ptsToUninit (p + 0x20#64) 4 ∗
      ptsToUninit (p + 0x24#64) 4) ⊢ ptsToUninit p 40 := by
    rw [show (40 : Nat) = 36 + 4 from rfl, ptsToUninit_add (by decide),
        show (36 : Nat) = 32 + 4 from rfl, ptsToUninit_add (by decide),
        show (32 : Nat) = 28 + 4 from rfl, ptsToUninit_add (by decide),
        show (28 : Nat) = 24 + 4 from rfl, ptsToUninit_add (by decide),
        show (24 : Nat) = 20 + 4 from rfl, ptsToUninit_add (by decide),
        show (20 : Nat) = 16 + 4 from rfl, ptsToUninit_add (by decide),
        show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
    sep_cancel
  refine Entails.trans ?_ (bupd_intro _); sep_rw [hm]; sep_cancel

private theorem pack_rustVecU8_fixed {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n) (hn : 0 < n)
    (hn63 : n < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢ RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen, show n ≠ 0 by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl n, hn63, hne, hbnd⟩, emp_sepConj]; sep_perm

private theorem pack_sd0 {block : BitVec 64 → Nat → SepProp}
    {base oikBuf tikBuf rkBuf ekBuf pqBuf : BitVec 64} {pqCap : Nat}
    {ourIk theirIk : IdentityKey} {rk : List (BitVec 8)} {theirEk : PublicKey}
    {pqState scTail ppkTail pkbTail : List (BitVec 8)}
    (hbase344 : base.toNat + 344 ≤ 2 ^ 64)
    (hoik33 : ourIk.serialize.length = 33) (hoikNe : oikBuf ≠ 0#64)
    (hoikBnd : oikBuf.toNat + 33 ≤ 2 ^ 64)
    (htik33 : theirIk.serialize.length = 33) (htikNe : tikBuf ≠ 0#64)
    (htikBnd : tikBuf.toNat + 33 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hrkNe : rkBuf ≠ 0#64) (hrkBnd : rkBuf.toNat + 32 ≤ 2 ^ 64)
    (hek33 : theirEk.serialize.length = 33) (hekNe : ekBuf ≠ 0#64)
    (hekBnd : ekBuf.toNat + 33 ≤ 2 ^ 64)
    (hpqLe : pqState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hscTail : scTail.length = 96) (hppkTail : ppkTail.length = 40)
    (hpkbTail : pkbTail.length = 24) :
    (ptsToU64 base .full 33#64 ∗ ptsToU64 (base + 8#64) .full oikBuf ∗
      ptsToU64 (base + 0x10#64) .full 33#64 ∗ ptsToU64 (base + 0x18#64) .full 33#64 ∗
      ptsToU64 (base + 0x20#64) .full tikBuf ∗ ptsToU64 (base + 0x28#64) .full 33#64 ∗
      ptsToU64 (base + 0x30#64) .full 32#64 ∗ ptsToU64 (base + 0x38#64) .full rkBuf ∗
      ptsTo (base + 0x40#64) .full (leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0)) ∗
      ptsToU64 (base + 0x50#64) .full 8#64 ∗ ptsToU64 (base + 0x58#64) .full 0#64 ∗
      ptsToU64 (base + 0x60#64) .full 33#64 ∗ ptsToU64 (base + 0x68#64) .full ekBuf ∗
      ptsToU64 (base + 0x70#64) .full 33#64 ∗
      ptsTo (base + 0x78#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x98#64) .full scTail ∗
      ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x100#64) .full ppkTail ∗
      ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x130#64) .full pkbTail ∗
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) ∗
      ptsTo oikBuf .full ourIk.serialize ∗ block oikBuf 33 ∗
      ptsTo tikBuf .full theirIk.serialize ∗ block tikBuf 33 ∗
      ptsTo rkBuf .full rk ∗ block rkBuf 32 ∗
      ptsTo ekBuf .full theirEk.serialize ∗ block ekBuf 33 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqState ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
         block pqBuf pqCap)) ⊢
    SessionStructureOwn block base .full
      (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) := by
  have hcst480 : leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0) =
      leBytes64 32#64 ++ leBytes64 0#64 := by decide
  have hcst490 : leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0) =
      leBytes32 4#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) := by decide
  have hsplit490 :
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) =
      (ptsToU32 (base + 0x148#64) .full 4#32 ∗ ptsToU32 (base + 0x14c#64) .full 0#32 ∗
        ptsToU32 (base + 0x150#64) .full 0#32 ∗ ptsToU32 (base + 0x154#64) .full 0#32) := by
    rw [hcst490, ptsTo_append (by simp), show (leBytes32 4#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hcst480, AtomSep.Pure.leBytes128_append, hsplit490,
      ← ptsToU64_pair_eq (base + 0x40#64), ← ptsToU64_pair_eq (base + 0x78#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hoik := pack_rustVecU8_fixed (block := block) (hdrPtr := base) (n := 33)
    (by omega) hoik33 (by decide) (by decide) hoikNe hoikBnd
  have htik := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x18#64) (n := 33)
    (by bv_omega) htik33 (by decide) (by decide) htikNe htikBnd
  have hrk := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x30#64) (n := 32)
    (by bv_omega) hrk32 (by decide) (by decide) hrkNe hrkBnd
  have hek := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x60#64) (n := 33)
    (by bv_omega) hek33 (by decide) (by decide) hekNe hekBnd
  have hrc : (ptsToU64 (base + 0x48#64) .full 0#64 ∗ ptsToU64 (base + 0x50#64) .full 8#64 ∗
      ptsToU64 (base + 0x58#64) .full 0#64) ⊢ VecProtoChainOwn block (base + 0x48#64) .full [] := by
    dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide,
      by decide⟩, emp_sepConj]
    sep_perm
  have hpq : (ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (base + 0x80#64) .full pqBuf ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗
        ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
        block pqBuf pqCap)) ⊢ RustVecU8Own block (base + 0x78#64) .full pqState := by
    dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]; sep_perm
  have hsc : (ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x98#64) .full scTail) ⊢
      OptProtoChainOwn block (base + 0x90#64) .full none := by
    dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ scTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hscTail⟩, emp_sepConj]; sep_perm
  have hppk : (ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x100#64) .full ppkTail) ⊢
      OptPendingPreKeyOwn block (base + 0xf8#64) .full none := by
    dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ppkTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hppkTail⟩, emp_sepConj]; sep_perm
  have hpkb : (ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗
      ptsTo (base + 0x130#64) .full pkbTail) ⊢
      OptPendingKyberOwn block (base + 0x128#64) .full none := by
    dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ pkbTail)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpkbTail⟩, emp_sepConj]; sep_perm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hoik htik hrk hek
  dsimp only [SessionStructureOwn, protoSessionNew]
  rw [show (4#8 : BitVec 8).zeroExtend 32 = 4#32 from rfl, pure_eq_emp hbase344, emp_sepConj]
  sep_rw [hoik, htik, hrk, hrc, hek, hpq, hsc, hppk, hpkb]; sep_cancel

private theorem forget_err_ab (p : BitVec 64) (errBs pad4 pad48 : List (BitVec 8))
    (hpad4 : pad4.length = 4) (hpad48 : pad48.length = 48) :
    (ptsToUninit p 4 ∗
      ptsTo (p + 4#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
      ptsTo (p + 36#64) .full (leBytes128 (word128OfBytesLE errBs 32)) ∗
      ptsToUninit (p + 52#64) 228 ∗
      ptsToU32 (p + 280#64) .full 1#32 ∗ ptsTo (p + 284#64) .full pad4 ∗
      ptsTo (p + 288#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
      ptsTo (p + 304#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
      ptsTo (p + 320#64) .full (leBytes128 (word128OfBytesLE errBs 32)) ∗
      ptsTo (p + 336#64) .full pad48 ∗ ptsToUninit (p + 384#64) 288) ⊢
    |==> ptsToUninit p 672 := by
  dsimp only [ptsToU32]
  sep_rw [u128_uninit (p + 4#64) (word128OfBytesLE errBs 0),
          u128_uninit (p + 20#64) (word128OfBytesLE errBs 16),
          u128_uninit (p + 36#64) (word128OfBytesLE errBs 32),
          u32_uninit (p + 280#64) 1#32,
          ptsTo_to_uninit (p := p + 284#64) (n := 4) hpad4,
          u128_uninit (p + 288#64) (word128OfBytesLE errBs 0),
          u128_uninit (p + 304#64) (word128OfBytesLE errBs 16),
          u128_uninit (p + 320#64) (word128OfBytesLE errBs 32),
          ptsTo_to_uninit (p := p + 336#64) (n := 48) hpad48]
  refine Entails.trans ?_ (bupd_intro _)
  conv_rhs =>
    rw [show (672 : Nat) = 384 + 288 from rfl, ptsToUninit_add (by decide),
        show (384 : Nat) = 336 + 48 from rfl, ptsToUninit_add (by decide),
        show (336 : Nat) = 320 + 16 from rfl, ptsToUninit_add (by decide),
        show (320 : Nat) = 304 + 16 from rfl, ptsToUninit_add (by decide),
        show (304 : Nat) = 288 + 16 from rfl, ptsToUninit_add (by decide),
        show (288 : Nat) = 284 + 4 from rfl, ptsToUninit_add (by decide),
        show (284 : Nat) = 280 + 4 from rfl, ptsToUninit_add (by decide),
        show (280 : Nat) = 52 + 228 from rfl, ptsToUninit_add (by decide),
        show (52 : Nat) = 36 + 16 from rfl, ptsToUninit_add (by decide),
        show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
        show (20 : Nat) = 4 + 16 from rfl, ptsToUninit_add (by decide)]
  sep_cancel

private theorem forget_acc_all (p : BitVec 64) (rk pqrKey : List (BitVec 8)) (ck : ChainKey) :
    (ptsToU32 (p + 280#64) .full 0#32 ∗
      ptsTo (p + 284#64) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
      ptsTo (p + 300#64) .full (leBytes128 (word128OfBytesLE rk 16)) ∗
      ptsTo (p + 316#64) .full (leBytes128 (word128OfBytesLE pqrKey 0)) ∗
      ptsTo (p + 332#64) .full (leBytes128 (word128OfBytesLE pqrKey 16)) ∗
      ptsTo (p + 348#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
      ptsTo (p + 364#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16)) ∗
      ptsToU32 (p + 380#64) .full ck.index) ⊢
    |==> (ptsToUninit (p + 280#64) 16 ∗ ptsToUninit (p + 296#64) 4 ∗
          ptsToUninit (p + 300#64) 16 ∗ ptsToUninit (p + 316#64) 4 ∗
          ptsToUninit (p + 320#64) 64) := by
  dsimp only [ptsToU32]
  sep_rw [u32_uninit (p + 280#64) 0#32,
          u128_uninit (p + 284#64) (word128OfBytesLE rk 0),
          u128_uninit (p + 300#64) (word128OfBytesLE rk 16),
          u128_uninit (p + 316#64) (word128OfBytesLE pqrKey 0),
          u128_uninit (p + 332#64) (word128OfBytesLE pqrKey 16),
          u128_uninit (p + 348#64) (word128OfBytesLE (keyToBytes32 ck.key) 0),
          u128_uninit (p + 364#64) (word128OfBytesLE (keyToBytes32 ck.key) 16),
          u32_uninit (p + 380#64) ck.index]
  refine Entails.trans ?_ (bupd_intro _)
  have ha : (ptsToUninit (p + 280#64) 4 ∗ ptsToUninit (p + 284#64) 16 ∗
      ptsToUninit (p + 300#64) 16 ∗ ptsToUninit (p + 316#64) 16 ∗
      ptsToUninit (p + 332#64) 16 ∗ ptsToUninit (p + 348#64) 16 ∗
      ptsToUninit (p + 364#64) 16 ∗ ptsToUninit (p + 380#64) 4) ⊢
      ptsToUninit (p + 280#64) 104 := by
    rw [show (104 : Nat) = 100 + 4 from rfl, ptsToUninit_add (by decide),
        show (100 : Nat) = 84 + 16 from rfl, ptsToUninit_add (by decide),
        show (84 : Nat) = 68 + 16 from rfl, ptsToUninit_add (by decide),
        show (68 : Nat) = 52 + 16 from rfl, ptsToUninit_add (by decide),
        show (52 : Nat) = 36 + 16 from rfl, ptsToUninit_add (by decide),
        show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
        show (20 : Nat) = 4 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  have hb : ptsToUninit (p + 280#64) 104 ⊢
      (ptsToUninit (p + 280#64) 16 ∗ ptsToUninit (p + 296#64) 4 ∗
       ptsToUninit (p + 300#64) 16 ∗ ptsToUninit (p + 316#64) 4 ∗
       ptsToUninit (p + 320#64) 64) := by
    rw [show (104 : Nat) = 40 + 64 from rfl, ptsToUninit_add (by decide),
        show (40 : Nat) = 36 + 4 from rfl, ptsToUninit_add (by decide),
        show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
        show (20 : Nat) = 16 + 4 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  exact Entails.trans (by sep_perm) (Entails.trans ha hb)

private theorem split_uninit_392 (p : BitVec 64) :
    (ptsToUninit (p + 280#64) 40 ∗ ptsToUninit (p + 320#64) 64 ∗
      ptsToUninit (p + 384#64) 288) ⊢
    (ptsToUninit (p + 280#64) 16 ∗ ptsToUninit (p + 296#64) 16 ∗
     ptsToUninit (p + 312#64) 16 ∗ ptsToUninit (p + 328#64) 16 ∗
     ptsToUninit (p + 344#64) 16 ∗ ptsToUninit (p + 360#64) 16 ∗
     ptsToUninit (p + 376#64) 16 ∗ ptsToUninit (p + 392#64) 8 ∗
     ptsToUninit (p + 400#64) 16 ∗ ptsToUninit (p + 416#64) 16 ∗
     ptsToUninit (p + 432#64) 96 ∗ ptsToUninit (p + 528#64) 8 ∗
     ptsToUninit (p + 536#64) 40 ∗ ptsToUninit (p + 576#64) 8 ∗
     ptsToUninit (p + 584#64) 24 ∗ ptsToUninit (p + 608#64) 16 ∗
     ptsToUninit (p + 624#64) 48) := by
  have hm : (ptsToUninit (p + 280#64) 40 ∗ ptsToUninit (p + 320#64) 64 ∗
      ptsToUninit (p + 384#64) 288) = ptsToUninit (p + 280#64) 392 := by
    rw [show (392 : Nat) = 104 + 288 from rfl, ptsToUninit_add (by decide),
        show (104 : Nat) = 40 + 64 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 (40 + 64) = 104#64 from rfl,
      BitVec.reduceAdd, sepConj_assoc]
  have h64 : ptsToUninit (p + 280#64) 64 =
      (ptsToUninit (p + 280#64) 48 ∗ ptsToUninit (p + 280#64 + 48#64) 16) :=
    ptsToUninit_add (addr := p + 280#64) (m := 48) (n := 16) (by decide)
  rw [hm]
  conv_lhs =>
    rw [show (392 : Nat) = 344 + 48 from rfl, ptsToUninit_add (by decide),
        show (344 : Nat) = 328 + 16 from rfl, ptsToUninit_add (by decide),
        show (328 : Nat) = 304 + 24 from rfl, ptsToUninit_add (by decide),
        show (304 : Nat) = 296 + 8 from rfl, ptsToUninit_add (by decide),
        show (296 : Nat) = 256 + 40 from rfl, ptsToUninit_add (by decide),
        show (256 : Nat) = 248 + 8 from rfl, ptsToUninit_add (by decide),
        show (248 : Nat) = 152 + 96 from rfl, ptsToUninit_add (by decide),
        show (152 : Nat) = 136 + 16 from rfl, ptsToUninit_add (by decide),
        show (136 : Nat) = 120 + 16 from rfl, ptsToUninit_add (by decide),
        show (120 : Nat) = 112 + 8 from rfl, ptsToUninit_add (by decide),
        show (112 : Nat) = 96 + 16 from rfl, ptsToUninit_add (by decide),
        show (96 : Nat) = 80 + 16 from rfl, ptsToUninit_add (by decide),
        show (80 : Nat) = 64 + 16 from rfl, ptsToUninit_add (by decide), h64,
        show (48 : Nat) = 32 + 16 from rfl, ptsToUninit_add (by decide),
        show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel

private theorem forget_ok_ab (p pqBuf : BitVec 64) (pqCap pqLen : Nat)
    (rk pqrKey : List (BitVec 8)) (ck : ChainKey) (hck32 : (keyToBytes32 ck.key).length = 32) :
    (ptsTo p .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pqLen) ∗
      ptsToUninit (p + 24#64) 8 ∗
      ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE pqrKey 0)) ∗
      ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE pqrKey 16)) ∗
      ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
      ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16)) ∗
      ptsToU32 (p + 96#64) .full ck.index ∗ ptsToUninit (p + 100#64) 12 ∗
      ptsTo (p + 112#64) .full (leBytes128 (word128OfBytesLE rk 0)) ∗
      ptsTo (p + 128#64) .full (leBytes128 (word128OfBytesLE rk 16)) ∗
      ptsTo (p + 144#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 (p + 176#64) .full ck.index ∗ ptsToUninit (p + 180#64) 12 ∗
      ptsToUninit (p + 192#64) 32 ∗ ptsToUninit (p + 224#64) 56 ∗
      ptsToUninit (p + 280#64) 344 ∗ ptsToUninit (p + 624#64) 48) ⊢
    |==> ptsToUninit p 672 := by
  dsimp only [ptsToU64, ptsToU32]
  sep_rw [u128_uninit p (pqBuf ++ BitVec.ofNat 64 pqCap),
          ptsTo_to_uninit (p := p + 16#64) (n := 8)
            (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 pqLen)),
          u128_uninit (p + 32#64) (word128OfBytesLE pqrKey 0),
          u128_uninit (p + 48#64) (word128OfBytesLE pqrKey 16),
          u128_uninit (p + 64#64) (word128OfBytesLE (keyToBytes32 ck.key) 0),
          u128_uninit (p + 80#64) (word128OfBytesLE (keyToBytes32 ck.key) 16),
          u32_uninit (p + 96#64) ck.index,
          u128_uninit (p + 112#64) (word128OfBytesLE rk 0),
          u128_uninit (p + 128#64) (word128OfBytesLE rk 16),
          ptsTo_to_uninit (p := p + 144#64) (n := 32) hck32,
          u32_uninit (p + 176#64) ck.index]
  refine Entails.trans ?_ (bupd_intro _)
  have h64 : ptsToUninit p 64 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16) := by
    rw [ptsToUninit_add (addr := p) (m := 32) (n := 32) (by decide),
        ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h32_64 : ptsToUninit (p + 64#64) 32 =
      (ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16) := by
    rw [ptsToUninit_add (addr := p + 64#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  conv_rhs =>
    rw [show (672 : Nat) = 624 + 48 from rfl, ptsToUninit_add (by decide),
        show (624 : Nat) = 280 + 344 from rfl, ptsToUninit_add (by decide),
        show (280 : Nat) = 224 + 56 from rfl, ptsToUninit_add (by decide),
        show (224 : Nat) = 192 + 32 from rfl, ptsToUninit_add (by decide),
        show (192 : Nat) = 180 + 12 from rfl, ptsToUninit_add (by decide),
        show (180 : Nat) = 176 + 4 from rfl, ptsToUninit_add (by decide),
        show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide),
        show (144 : Nat) = 128 + 16 from rfl, ptsToUninit_add (by decide),
        show (128 : Nat) = 112 + 16 from rfl, ptsToUninit_add (by decide),
        show (112 : Nat) = 100 + 12 from rfl, ptsToUninit_add (by decide),
        show (100 : Nat) = 96 + 4 from rfl, ptsToUninit_add (by decide),
        show (96 : Nat) = 64 + 32 from rfl, ptsToUninit_add (by decide), h32_64, h64,
        show (32 : Nat) = 24 + 8 from rfl, ptsToUninit_add (by decide),
        show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide)]
  sep_cancel

/-! ## 3. Generic Parameterized `initialize_bob_session` Contract -/

private def initBobCalleesGen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (spqrMinVer : BitVec 32)
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat) : CalleeEnv :=
  calleeEnvOfList pl protoInitBobSessionMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pPtr aPtr sretPtr unauth aKey pa sa,
      s = abiCallSpecSret 1 0 (spqrInitialStateB2AVerCallSpec spqrMinVer spqrInitB2A m.Heap m.Block
        (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
        pPtr aPtr sretPtr .full .full unauth aKey pa sa),
    fun s => ∃ sretPtr selfPtr kpPtr ckPtr dqKp sd kp ck pa sa,
      s = abiCallSpecSret 3 0 (sessionStateWithSenderChainSpec m.Heap m.Block
        sretPtr selfPtr kpPtr ckPtr dqKp .full sd kp ck pa sa
        sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
        (sessionStateWithSenderChainStackNeed m)),
    fun s => ∃ pkPtr pk pa sa,
      s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dqP pk pa sa),
    fun _ => False,
    fun s => ∃ sretAccPtr,
      s = abiCallSpecSret 1 0 (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre m.Heap m.Block
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed),
    fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False
  ]

private theorem split_ab_672_init (p : BitVec 64) :
    ptsToUninit p 672 =
      (ptsToUninit p 280 ∗ ptsToUninit (p + 280#64) 104 ∗ ptsToUninit (p + 384#64) 288) := by
  rw [show (672 : Nat) = 384 + 288 from rfl, ptsToUninit_add (by decide),
      show (384 : Nat) = 280 + 104 from rfl, ptsToUninit_add (by decide)]
  simp only [sepConj_assoc]

private theorem split_ab_ok (p : BitVec 64) :
    ptsToUninit p 280 = (ptsToUninit p 32 ∗
      ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
      ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 12 ∗
      ptsToUninit (p + 112#64) 32 ∗ ptsToUninit (p + 144#64) 32 ∗
      ptsToUninit (p + 176#64) 4 ∗ ptsToUninit (p + 180#64) 12 ∗
      ptsToUninit (p + 192#64) 32 ∗ ptsToUninit (p + 224#64) 56) := by
  have h64 : ptsToUninit p 64 = (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32) :=
    ptsToUninit_add (addr := p) (m := 32) (n := 32) (by decide)
  rw [show (280 : Nat) = 224 + 56 from rfl, ptsToUninit_add (by decide),
      show (224 : Nat) = 192 + 32 from rfl, ptsToUninit_add (by decide),
      show (192 : Nat) = 180 + 12 from rfl, ptsToUninit_add (by decide),
      show (180 : Nat) = 176 + 4 from rfl, ptsToUninit_add (by decide),
      show (176 : Nat) = 144 + 32 from rfl, ptsToUninit_add (by decide),
      show (144 : Nat) = 112 + 32 from rfl, ptsToUninit_add (by decide),
      show (112 : Nat) = 100 + 12 from rfl, ptsToUninit_add (by decide),
      show (100 : Nat) = 96 + 4 from rfl, ptsToUninit_add (by decide),
      show (96 : Nat) = 64 + 32 from rfl, ptsToUninit_add (by decide), h64]
  simp only [sepConj_assoc]

private theorem initBob_err_blk1 (callees : CalleeEnv) (ab : Nat → BitVec 64)
    (sretPtr : BitVec 64) (errBs pad4 pad48 : List (BitVec 8))
    (hpad4 : pad4.length = 4) (hpad48 : pad48.length = 48) (herrBsLen : errBs.length = 48)
    (F : SepProp) (post tailPost : List VDec.IR.Val → SepProp)
    (hpost : ∀ tail288 : List (BitVec 8), tail288.length = 288 →
      (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
       ptsTo (sretPtr + 8#64) .full errBs ∗
       ptsTo (sretPtr + 56#64) .full tail288 ∗
       ptsToUninit (ab 0) 672 ∗ F) ⊢ post []) :
    IRReaches protoInitBobSessionIR callees ab post 1 [.i64 sretPtr]
      (ptsToUninit (ab 0) 280 ∗ ptsToU32 (ab 0 + 280#64) .full 1#32 ∗
       ptsTo (ab 0 + 284#64) .full pad4 ∗ ptsTo (ab 0 + 288#64) .full errBs ∗
       ptsTo (ab 0 + 336#64) .full pad48 ∗ ptsToUninit (ab 0 + 384#64) 288 ∗
       ptsToUninit sretPtr 344 ∗ F) tailPost := by
  ir_sep_rw [split48_16 herrBsLen]
  have hab_err_sp : ptsToUninit (ab 0) 280 = (ptsToUninit (ab 0) 4 ∗
      ptsToUninit (ab 0 + 4#64) 16 ∗ ptsToUninit (ab 0 + 20#64) 16 ∗
      ptsToUninit (ab 0 + 36#64) 16 ∗ ptsToUninit (ab 0 + 52#64) 228) := by
    rw [show (280 : Nat) = 52 + 228 from rfl, ptsToUninit_add (by decide),
        show (52 : Nat) = 36 + 16 from rfl, ptsToUninit_add (by decide),
        show (36 : Nat) = 20 + 16 from rfl, ptsToUninit_add (by decide),
        show (20 : Nat) = 4 + 16 from rfl, ptsToUninit_add (by decide)]
    simp only [sepConj_assoc]
  ir_sep_rw [hab_err_sp]
  have hsret_sp : ptsToUninit sretPtr 344 = (ptsToUninit sretPtr 8 ∗
      ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 16 ∗
      ptsToUninit (sretPtr + 40#64) 16 ∗ ptsToUninit (sretPtr + 56#64) 288) := by
    rw [show (344 : Nat) = 8 + 336 from rfl, ptsToUninit_add (by decide),
        show (336 : Nat) = 16 + 320 from rfl, ptsToUninit_add (by decide),
        show (320 : Nat) = 16 + 304 from rfl, ptsToUninit_add (by decide),
        show (304 : Nat) = 16 + 288 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hsret_sp]
  ir_blk protoInitBobSession_ir_1
  simp only [hq_idem, BitVec.add_assoc]
  have hre48 : (ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
      ptsTo (sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE errBs 32))) =
      ptsTo (sretPtr + 8#64) .full errBs := by
    rw [split48_16 herrBsLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hre48]
  ir_materialize_uninit (sretPtr + 56#64), tail288, htail288
  ir_sep_apply (forget_err_ab (ab 0) errBs pad4 pad48 hpad4 hpad48)
  ir_blk protoInitBobSession_ir_6
  refine Entails.trans (by sep_cancel : _ ⊢
    (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
     ptsTo (sretPtr + 8#64) .full errBs ∗
     ptsTo (sretPtr + 56#64) .full tail288 ∗
     ptsToUninit (ab 0) 672 ∗ F)) (hpost tail288 htail288)

private theorem initBob_blk4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (spqrMinVer : BitVec 32) (m : MallocngIface onExit pl)
    (callees : CalleeEnv) (ab : Nat → BitVec 64)
    (sretPtr paramsPtr ourRatchetKpPtr pqBuf : BitVec 64) (dqP dqRkp : Dfrac)
    (ourIk theirIk : IdentityKey) (theirEk : PublicKey) (ourRatchetKp : KeyPair)
    (rk pqrKey pqState : List (BitVec 8)) (ck : ChainKey) (selfSess : Bool)
    (pqCap pa2 sa2 : Nat)
    (hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64) (hab0_al : (ab 0).toNat % 16 = 0)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hpqr32 : pqrKey.length = 32)
    (hpqLe : pqState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hpa2_bd : sessionStateNewPhysNeed + sessionStateWithSenderChainPhysNeed ≤ pa2)
    (hsa2_bd : sessionStateNewSlotsNeed + sessionStateWithSenderChainSlotsNeed ≤ sa2)
    (hcall0 : ∀ pa sa, callees.hasCall 0
      (abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)))
    (hcall1 : callees.hasCall 1 (abiCallSpec 0 0 rustNoAllocShimSpec))
    (hcall3 : ∀ sretP selfP kpP ckP dqKp sd kp ck pa sa, callees.hasCall 3
      (abiCallSpecSret 3 0 (sessionStateWithSenderChainSpec m.Heap m.Block
        sretP selfP kpP ckP dqKp .full sd kp ck pa sa
        sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
        (sessionStateWithSenderChainStackNeed m))))
    (hcall4 : ∀ pkP pk pa sa, callees.hasCall 4
      (abiCallSpec 1 2 (publicKeySerializeSpec m pkP dqP pk pa sa)))
    (hsym11 : callees.symAddr 11 = pl.atomAddr cst16_off480AtomId)
    (hsym12 : callees.symAddr 12 = pl.atomAddr cst16_off490AtomId)
    (F : SepProp) (post tailPost : List VDec.IR.Val → SepProp)
    (hpost : ∀ pa7 sa7 : Nat,
      pa2 - sessionStateNewPhysNeed - sessionStateWithSenderChainPhysNeed ≤ pa7 →
      sa2 - sessionStateNewSlotsNeed - sessionStateWithSenderChainSlotsNeed ≤ sa7 →
      (SessionStructureOwn m.Block sretPtr .full
          { protoSessionNew 4#8 ourIk theirIk rk theirEk pqState with
            senderChain := some
              { senderRatchetKey := ourRatchetKp.publicKey.serialize
                senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
                messageKeys := []
                chainKey := some (.ofChainKey ck) } } ∗
       PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
       PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
       PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
       KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
       m.Heap pa7 sa7 ∗
       ptsToUninit (ab 0) 672 ∗ F) ⊢ post []) :
    IRReaches protoInitBobSessionIR callees ab post 4
      [.i64 paramsPtr, .i64 ourRatchetKpPtr, .i64 sretPtr]
      (ptsToU64 (ab 0) .full 0#64 ∗
       ptsTo (ab 0 + 8#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pqState.length) ∗
       ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE pqrKey 0)) ∗
       ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE pqrKey 16)) ∗
       ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 0)) ∗
       ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 ck.key) 16)) ∗
       ptsToU32 (ab 0 + 96#64) .full ck.index ∗ ptsToUninit (ab 0 + 100#64) 12 ∗
       ptsTo (ab 0 + 112#64) .full rk ∗
       ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗
       ptsToU32 (ab 0 + 176#64) .full ck.index ∗ ptsToUninit (ab 0 + 180#64) 12 ∗
       ptsToUninit (ab 0 + 224#64) 56 ∗
       SpqrRawParamsOwn (ab 0 + 280#64) (ab 0 + 192#64) .full .full pqrKey
         (if selfSess then 0xffffffff#32 else 25000#32) 2000#32 1#32 1#32 spqrMinVer ∗
       ptsToUninit (ab 0 + 320#64) 64 ∗ ptsToUninit (ab 0 + 384#64) 288 ∗
       IdentityKeyAt paramsPtr dqP ourIk ∗
       IdentityKeyAt (paramsPtr + 128#64) dqP theirIk ∗
       PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
       KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
       ptsToUninit sretPtr 344 ∗
       ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
       ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes ∗
       (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗
          ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
          m.Block pqBuf pqCap) ∗
       m.Heap pa2 sa2 ∗ F) tailPost := by
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hssn_p : sessionStateNewPhysNeed = 3 * mallocPhysCost 33 + mallocPhysCost 32 := rfl
  have hssn_s : sessionStateNewSlotsNeed = 3 * mallocSlotsCost 33 + mallocSlotsCost 32 := rfl
  ir_blk protoInitBobSession_ir_4
  simp only [hq_idem]
  ir_sep_apply (ptsTo_to_uninit (p := ab 0 + 24#64) (n := 8)
    (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 pqState.length)))
  dsimp only [IdentityKeyAt]
  ir_call (publicKeySerializeSpec m paramsPtr dqP ourIk.publicKey pa2 sa2) with oikBuf oikLen
  rotate_left 1; · exact hcall4 paramsPtr ourIk.publicKey pa2 sa2
  · exact ⟨rfl, by omega, by omega⟩
  dsimp only [BoxSliceRegsOwn]
  have hoik33 : ourIk.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, ourIk.publicKey.bytes.toList_length]
  ir_pure_left ⟨_, hoikNe, hoikBnd, hoikLen⟩
  rw [hoik33] at hoikBnd hoikLen ⊢; simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  subst oikLen
  ir_steps
  ir_call (publicKeySerializeSpec m (paramsPtr + 128#64) dqP theirIk.publicKey
    (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)) with tikBuf tikLen
  rotate_left 1
  · exact hcall4 (paramsPtr + 128#64) theirIk.publicKey
      (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)
  · exact ⟨rfl, by omega, by omega⟩
  dsimp only [BoxSliceRegsOwn]
  have htik33 : theirIk.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, theirIk.publicKey.bytes.toList_length]
  ir_pure_left ⟨_, htikNe, htikBnd, htikLen⟩
  rw [htik33] at htikBnd htikLen ⊢; simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  subst tikLen
  ir_steps; ir_call rustNoAllocShimSpec
  ir_steps
  set pa4 := pa2 - mallocPhysCost 33 - mallocPhysCost 33
  set sa4 := sa2 - mallocSlotsCost 33 - mallocSlotsCost 33
  ir_call (rdlAllocSpec m.Heap m.Block pa4 sa4 m.mallocStackNeed) with rkBuf
  rotate_left 1; · exact hcall0 pa4 sa4
  · exact ⟨by decide, by decide, by decide, by decide,
      by change mallocPhysCost 32 ≤ pa4; dsimp only [pa4]; omega,
      by change mallocSlotsCost 32 ≤ sa4; dsimp only [sa4]; omega⟩
  ir_pure_left ⟨hrkNe, _, _, hrkBnd⟩
  rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hrkBnd ⊢
  ir_steps; ir_branch hoom; · exfalso; simp [hrkNe] at hoom
  ir_sep_apply (forget_spqr_params_gen spqrMinVer (ab 0 + 280#64) (ab 0 + 192#64) pqrKey
    (if selfSess then 0xffffffff#32 else 25000#32) hpqr32)
  ir_sep_apply (split_uninit_392 (ab 0))
  ir_sep_rw [split32_16 (p := ab 0 + 112#64) hrk32]
  simp only [BitVec.add_assoc]
  ir_blk protoInitBobSession_ir_5
  set pa5 := pa4 - mallocPhysCost 32
  set sa5 := sa4 - mallocSlotsCost 32
  ir_call (publicKeySerializeSpec m (paramsPtr + 160#64) dqP theirEk pa5 sa5) with ekBuf ekLen
  rotate_left 1; · exact hcall4 (paramsPtr + 160#64) theirEk pa5 sa5
  · exact ⟨rfl, by dsimp only [pa5, pa4]; omega, by dsimp only [sa5, sa4]; omega⟩
  dsimp only [BoxSliceRegsOwn]
  have hek33 : theirEk.serialize.length = 33 := by
    simp [PublicKey.serialize, theirEk.bytes.toList_length]
  ir_pure_left ⟨_, hekNe, hekBnd, hekLen⟩
  rw [hek33] at hekBnd hekLen ⊢; simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  subst ekLen
  ir_steps; rw [hsym11, hsym12]
  have hw64_idem : ∀ w : BitVec 64, word64OfBytesLE (leBytes64 w) 0 = w := fun w => by simp
  simp only [hq_idem, hw64_idem, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_sep_rw [(split32_16 (p := rkBuf) hrk32).symm]
  ir_materialize_uninit (ab 0 + 432#64), scTail, hscTail
  ir_materialize_uninit (ab 0 + 536#64), ppkTail, hppkTail
  ir_materialize_uninit (ab 0 + 584#64), pkbTail, hpkbTail
  have hpack_s := pack_sd0 (block := m.Block) (base := ab 0 + 280#64) (oikBuf := oikBuf)
    (tikBuf := tikBuf) (rkBuf := rkBuf) (ekBuf := ekBuf) (pqBuf := pqBuf) (pqCap := pqCap)
    (ourIk := ourIk) (theirIk := theirIk) (rk := rk) (theirEk := theirEk) (pqState := pqState)
    (scTail := scTail) (ppkTail := ppkTail) (pkbTail := pkbTail)
    (by bv_omega) hoik33 hoikNe hoikBnd htik33 htikNe htikBnd hrk32 hrkNe hrkBnd
    hek33 hekNe hekBnd hpqLe hpq63 hpqNe hpqBnd hscTail hppkTail hpkbTail
  simp only [BitVec.add_assoc, BitVec.reduceAdd, vecNoneNicheWord] at hpack_s
  rw [show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl,
      show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl]
  ir_sep_apply hpack_s
  have hpack_ck : (ptsTo (ab 0 + 144#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 (ab 0 + 176#64) .full ck.index) ⊢ ChainKeyAt (ab 0 + 144#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  ir_sep_apply hpack_ck
  set pa6 := pa5 - mallocPhysCost 33
  set sa6 := sa5 - mallocSlotsCost 33
  ir_call (abiCallSpecSret 3 0 (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr
    (ab 0 + 280#64) ourRatchetKpPtr (ab 0 + 144#64) dqRkp .full
    (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) ourRatchetKp ck pa6 sa6
    sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
    (sessionStateWithSenderChainStackNeed m)))
  rotate_left 1
  · exact hcall3 sretPtr (ab 0 + 280#64) ourRatchetKpPtr (ab 0 + 144#64) dqRkp _ ourRatchetKp
      ck pa6 sa6
  · exact ⟨rfl, by bv_omega, rfl, by bv_omega, hsretAl, hsret344,
      by dsimp only [pa6, pa5, pa4]; omega,
      by dsimp only [sa6, sa5, sa4]; omega⟩
  ir_exists pa7; ir_exists sa7; ir_pure_left ⟨hpa7_lo, hsa7_lo⟩
  ir_steps
  dsimp only [ChainKeyAt]; ir_pure_left _
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_apply (forget_ok_ab (ab 0) pqBuf pqCap pqState.length rk pqrKey ck hck32)
  ir_blk protoInitBobSession_ir_6
  refine Entails.trans (by sep_cancel : _ ⊢
    (SessionStructureOwn m.Block sretPtr .full _ ∗
     PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
     PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
     PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
     KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
     m.Heap pa7 sa7 ∗
     ptsToUninit (ab 0) 672 ∗ F))
    (hpost pa7 sa7 (by dsimp only [pa6, pa5, pa4] at hpa7_lo; omega)
      (by dsimp only [sa6, sa5, sa4] at hsa7_lo; omega))

private theorem build_initBobCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (spqrMinVer : BitVec 32)
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed subStack : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr_init : ∀ pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa,
      AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
        (spqrInitialStateB2AVerCallSpec spqrMinVer spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa))
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre m.Heap m.Block
          sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hsub_le : Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ subStack) :
    VDec.Lift.CalleeAbiEnv onExit initializeBobSessionAtom pl ctx subStack
      protoInitBobSessionMachCFG.symSigs
      (initBobCalleesGen preDecapsOk acceptEval bobPre spqrMinVer spqrInitB2A m
        paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed)
      protoInitBobSessionMachCFG.sretSyms := by
  have hnoVen : ∀ {t : AtomSep.ObjLink.TargetRef} (r : AtomSep.ObjLink.RelocSite),
      r ∈ initializeBobSessionAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = t → pl.veneerAt initializeBobSessionAtom.id r.offset = none :=
    fun r hr hk ht => protoInitBobSession_noVen pl
      (fun off _ => hpl.no_veneers initializeBobSessionAtom.id off) r hr hk ht
  have hsub_acc : acceptStackNeed ≤ subStack := Nat.le_trans (Nat.le_max_left _ _) hsub_le
  have hsub_post : initBobPostAcceptSubStack m ≤ subStack :=
    Nat.le_trans (Nat.le_max_right _ _) hsub_le
  have hsub_spqr : 65536 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ subStack :=
    Nat.le_trans (Nat.le_max_left _ _) hsub_post
  have hsub_wsc : sessionStateWithSenderChainStackNeed m ≤ subStack :=
    Nat.le_trans (Nat.le_max_right _ _) hsub_post
  have hsub_malloc : m.mallocStackNeed ≤ subStack :=
    Nat.le_trans (Nat.le_add_left _ 65536)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) 65536) hsub_spqr)
  have hsub_pkser : 32 + m.mallocStackNeed ≤ subStack := by
    have hm' := Nat.le_trans
      (Nat.add_le_add_left (Nat.le_max_left m.mallocStackNeed m.reallocStackNeed) 65536) hsub_spqr
    omega
  exact calleeAbiEnv_ofList fun i _ h => match i with
    | 0 => by
      cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht)
        fun _ ⟨pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec]; omega,
          rt.rust_alloc_ok m pa sa hrt hm⟩
    | 1 => by
      cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht) fun _ hs =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec]; omega,
          rt.rust_no_alloc_shim_ok hrt⟩
    | 2 => by
      cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
        fun _ ⟨pPtr, aPtr, sretP, unauth, aKey, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [spqrInitialStateB2AVerCallSpec]; omega,
          hspqr_init pPtr aPtr sretP .full .full unauth aKey pa sa⟩
    | 3 => by
      cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
        fun _ ⟨sretP, selfP, kpP, ckP, dqKp, sd, kp, ck, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [sessionStateWithSenderChainSpec]; omega,
          session_state_with_sender_chain_sym_ok m sretP selfP kpP ckP dqKp .full sd kp ck pa sa
            sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
            (sessionStateWithSenderChainStackNeed m) hpl rt hcore hsess hdrop hrt hm
            (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
    | 4 => by
      cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht)
        fun _ ⟨pkP, pk, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeySerializeSpec]; omega,
          public_key_serialize_sym_ok m pkP dqP pk pa sa hpl rt hcore hrt hm⟩
    | 5 => by cases h; exact calleeEntryOk_falsePre fun _ hf => False.elim hf
    | 6 => by
      cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
        fun _ ⟨sretAccP, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [pqxdhAcceptSpecGen]; omega,
          haccept_ok sretAccP⟩
    | 7 | 8 | 10 | 11 | 12 => by cases h; exact calleeEntryOk_data
    | 9 => by cases h; exact calleeEntryOk_falsePre fun _ hf => False.elim hf
    | n + 13 => by cases h

private theorem csinv_maxJump (selfSess : Bool) :
    (if ConditionHolds .EQ
        (AtomSep.subPState (BitVec.zeroExtend 32 (if selfSess then 1#8 else 0#8)) 0#32) then
      25000#32 else ~~~0#32) = (if selfSess then 0xffffffff#32 else 25000#32) := by
  cases selfSess <;> decide

/-- Unified terminating `AbiCallOk` contract for clean `ratchet::initialize_bob_session`
parameterized by arbitrary `<Pqxdh as Handshake>::accept` and SPQR `min_version`. -/
theorem initialize_bob_session_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (ro470Bytes : List (BitVec 8)) (spqrMinVer : BitVec 32)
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
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl)
    (hro470 : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded ro470Bytes)
    (hro490 : ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes)
    (h470_eq : ro470Bytes =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 spqrMinVer)))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr_init : ∀ pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa,
      AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
        (spqrInitialStateB2AVerCallSpec spqrMinVer spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr srPtr dqParams dqKey unauth aKey pa sa))
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre m.Heap m.Block
          sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block preDecapsOk
        (pqxdhBobEvalWith spqrInitB2A acceptEval)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed bobPre) := by
  unfold initializeBobSessionSym; rw [hpl.sym_50]
  have hro480 : ctx ⊢ ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes :=
    Entails.trans hsess (Entails.trans (by unfold ProtocolSessionCoreCtx; sep_cancel)
      (Entails.trans (ro_alias_cst16_off480 hpl)
        (roDataAtomLoaded_noRelocs (atom := cst16_off480Atom) (by decide) (by decide))))
  have hro470_128 :
      ro470Bytes = leBytes128 (word128OfBytesLE ro470Bytes 0) := by
    have hlen : ro470Bytes.length = 16 := by rw [h470_eq]; simp
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega)]
  have hro470' : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded
      (leBytes128 (word128OfBytesLE ro470Bytes 0)) := by
    rwa [← hro470_128]
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr cst16_off470AtomId) .discarded
      (leBytes128 (word128OfBytesLE ro470Bytes 0)) ∗
    ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes
  let spec := initializeBobSessionSpec m.Heap m.Block preDecapsOk
    (pqxdhBobEvalWith spqrInitB2A acceptEval) sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr
    dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess ourRatchetKp physAvail slotsAvail physNeed slotsNeed stackNeed bobPre
  let specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => roCtx ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => by
      have hro : ctx ⊢ roCtx := by
        dsimp only [roCtx]
        exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro470'
          (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
            (AtomSep.sepConj_mono hro480 hro490)))
      exact Entails.trans (sepConj_mono_left _ hro) Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  let subStack := stackNeed - 768
  let callees := initBobCalleesGen preDecapsOk acceptEval bobPre spqrMinVer spqrInitB2A m
    paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed
  have hcallees := build_initBobCallees_ok preDecapsOk acceptEval bobPre spqrMinVer spqrInitB2A m
    paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed subStack
    hpl rt hcore hsess hdrop hrt hm hspqr_init haccept_ok
    (by dsimp only [subStack]; exact Nat.le_sub_of_add_le' hsn)
  have hsym7 : callees.symAddr 7 = pl.atomAddr cst16_off470AtomId := by
    simp [callees, initBobCalleesGen, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
      protoInitBobSessionMachCFG]
  have hsym11 : callees.symAddr 11 = pl.atomAddr cst16_off480AtomId := by
    simp [callees, initBobCalleesGen, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
      protoInitBobSessionMachCFG]
  have hsym12 : callees.symAddr 12 = pl.atomAddr cst16_off490AtomId := by
    simp [callees, initBobCalleesGen, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
      protoInitBobSessionMachCFG]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 initializeBobSessionAtom
    protoInitBobSessionMachCFG protoInitBobSessionHints protoInitBobSessionIR callees specC 2 0
    subStack hcode protoInitBobSession_decompiled protoInitBobSession_all64 rfl rfl rfl
    (by dsimp [specC, spec, initializeBobSessionSpec, protoInitBobSessionHints, subStack]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (by
        have h1 : initBobPostAcceptSubStack m ≤ subStack :=
          Nat.le_trans (Nat.le_max_right acceptStackNeed (initBobPostAcceptSubStack m))
            (Nat.le_sub_of_add_le' hsn)
        have h2 : 65536 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤
            initBobPostAcceptSubStack m := Nat.le_max_left _ _
        omega))
  refine irFnOkWith_abiSret2 fun ab sretA a0 a1 hab => ?_
  have hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64 := by
    have h := (hab.1 0 672 (by simp [protoInitBobSessionIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_al : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  rw [show VDec.IR.allocasUninit ab protoInitBobSessionIR.allocas 0 =
        ptsToUninit (ab 0) 672 ∗ emp from rfl]
  dsimp only [specC, spec, initializeBobSessionSpec, roCtx]
  ir_pure_left ⟨hsret_eq, ha0_eq, ha1_eq, hsretAl, hsret344, hterm, hbobPre, hphys, hslots⟩
  subst sretA a0 a1
  ir_sep_rw [split_ab_672_init (ab 0)]
  ir_blk protoInitBobSession_ir_0
  ir_call (abiCallSpecSret 1 0 (pqxdhAcceptSpecGen preDecapsOk acceptEval bobPre m.Heap m.Block
    (ab 0 + 280#64) paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
  rotate_left 1; · exact ⟨ab 0 + 280#64, rfl⟩
  · exact ⟨by bv_omega, rfl, by bv_omega, by bv_omega, hterm, hbobPre, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1_lo, hsa1_lo⟩
  dsimp only [pqxdhBobEvalWith]
  cases hacc : acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | error err =>
    dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
    ir_exists pad4; ir_exists pad48; ir_pure_left ⟨_, hpad4, hpad48⟩
    ir_exists rv; ir_pure_left hrvMatch
    ir_steps
    ir_branch hb0; · exfalso; simp at hb0
    ir_sep_apply (reloc_speVal_and_ne_neg2 m.Block rv (ab 0 + 280#64 + 8#64)
      (sretPtr + 8#64) (by bv_omega))
    ir_exists errBs; ir_pure_left ⟨herrBsLen, _⟩
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    refine IRReaches.conseq ?_
      (initBob_err_blk1 callees ab sretPtr errBs pad4 pad48 hpad4 hpad48 herrBsLen
        ((ptsTo (sretPtr + 8#64) .full errBs -∗
            SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv) ∗
         RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
           ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
         RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
         KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
         m.Heap pa1 sa1)
        _ _ fun tail288 htail288 => ?_)
    · sep_cancel
    dsimp only [abiCallPostSret, specC, spec, initializeBobSessionSpec,
      SessionStructureResultOwn, SignalProtocolErrorOwn]
    sep_rw [AtomSep.sepImp_mp (ptsTo (sretPtr + 8#64) .full errBs)
      (SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv)]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
        SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv ∗
        ptsTo (sretPtr + 56#64) .full tail288 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa1 sa1) ∗ (ptsToUninit (ab 0) 672 ∗ emp))) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa1)
    refine Entails.trans ?_ (sepExists_intro _ sa1)
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail288))
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret344, htail288⟩ Entails.rfl))
    refine Entails.trans ?_
      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ rv))))
    refine Entails.trans ?_
      (sepConj_mono_left _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hrvMatch Entails.rfl))))
    have hniche : (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord := rfl
    rw [hniche]; sep_cancel
  | ok keys =>
    rcases keys with ⟨rk, ck, pqrKey⟩
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    ir_pure_left _
    ir_pure_left ⟨_, hrk32, hpqr32⟩
    ir_pure_left _
    have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    ir_steps
    ir_branch hb0; swap; · exfalso; simp at hb0
    simp only [BitVec.add_assoc]
    ir_sep_rw [split32_16 hrk32, split32_16 hpqr32, split32_16 hck32]
    simp only [BitVec.add_assoc]
    ir_sep_rw [split_ab_ok (ab 0)]
    dsimp only [RecipientParamsOwn, IdentityKeyPairAt]
    ir_exists pad6; ir_pure_left ⟨hp304, hpad6⟩; ir_pure_left hpair64
    ir_blk protoInitBobSession_ir_2
    simp only [hq_idem, BitVec.add_assoc]
    ir_sep_apply (forget_acc_all (ab 0) rk pqrKey ck)
    ir_steps
    rw [hsym7]
    ir_steps
    simp only [hq_idem, BitVec.add_assoc]
    ir_sep_rw [(split32_16 (p := ab 0) hrk32).symm,
               (split32_16 (p := ab 0 + 112#64) hrk32).symm,
               (split32_16 (p := ab 0 + 144#64) hck32).symm,
               (split32_16 (p := ab 0 + 192#64) hpqr32).symm]
    ir_sep_apply (ptsTo_to_uninit (p := ab 0) (n := 32) hrk32)
    ir_materialize_uninit (ab 0 + 316#64), pad4_spqr, hpad4_spqr
    rw [csinv_maxJump selfSess, show BitVec.ofInt 64 192 = 192#64 from rfl]
    have hpack_spqr := pack_spqr_params_gen h470_eq (ab 0 + 280#64) (ab 0 + 192#64) pqrKey
      pad4_spqr (if selfSess then 0xffffffff#32 else 25000#32)
      (by bv_omega) hpad4_spqr (by bv_omega) (by bv_omega) hpqr32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_spqr
    ir_sep_apply hpack_spqr
    ir_call (abiCallSpecSret 1 0 (spqrInitialStateB2AVerCallSpec spqrMinVer spqrInitB2A
      m.Heap m.Block (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
      (ab 0 + 280#64) (ab 0 + 192#64) (ab 0) .full .full selfSess pqrKey pa1 sa1))
    rotate_left 1; · exact ⟨ab 0 + 280#64, ab 0 + 192#64, ab 0, selfSess, pqrKey, pa1, sa1, rfl⟩
    · exact ⟨by bv_omega, by bv_omega, hpqr32, by bv_omega, by bv_omega, by bv_omega,
        by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega,
        by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega⟩
    ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2_lo, hsa2_lo⟩
    ir_steps
    ir_branch hb2; swap; · exfalso; simp at hb2
    set pqState := spqrInitB2A selfSess pqrKey
    dsimp only [RustVecU8Own]
    ir_exists pqCap; ir_exists pqBuf; ir_pure_left ⟨_, hpqLe, hpq63, hpqNe, hpqBnd⟩
    have hpq_pair : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU64 (ab 0 + 16#64) .full pqBuf) =
        ptsTo (ab 0 + 8#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) := by
      rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (ab 0 + 8#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_sep_rw [hpq_pair]
    refine IRReaches.conseq ?_
      (initBob_blk4_ok spqrMinVer m callees ab sretPtr paramsPtr ourRatchetKpPtr pqBuf
        dqP dqRkp ourIk theirIk theirEk ourRatchetKp rk pqrKey pqState ck selfSess
        pqCap pa2 sa2 hab0_bnd hab0_al hsretAl hsret344 hrk32 hpqr32
        hpqLe hpq63 hpqNe hpqBnd
        (by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega)
        (by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega)
        (fun pa sa => ⟨pa, sa, rfl⟩) rfl
        (fun sretP selfP kpP ckP dqKp sd kp ck pa sa =>
          ⟨sretP, selfP, kpP, ckP, dqKp, sd, kp, ck, pa, sa, rfl⟩)
        (fun pkP pk pa sa => ⟨pkP, pk, pa, sa, rfl⟩)
        hsym11 hsym12
        (LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
         KeyPairAt (paramsPtr + 64#64) dqP ourSpkKp ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 192#64) dqP
           kpkPub kpkSec ∗
         ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
         LibsignalBinary.Proofs.Protocol.Pqxdh1a.OptKeyPairAt (paramsPtr + 232#64) dqP ourOpkKp ∗
         ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
         ptsTo (paramsPtr + 298#64) dqP pad6 ∗
         RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs)
        _ _ fun pa7 sa7 hpa7_lo hsa7_lo => ?_)
    · sep_cancel
    dsimp only [abiCallPostSret, specC, spec, initializeBobSessionSpec,
      SessionStructureResultOwn]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((SessionStructureOwn m.Block sretPtr .full _ ∗
        (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
         KeyPairAt (paramsPtr + 64#64) dqP ourSpkKp ∗
         PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
         PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
         LibsignalBinary.Proofs.Protocol.DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 192#64) dqP
           kpkPub kpkSec ∗
         ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
         LibsignalBinary.Proofs.Protocol.Pqxdh1a.OptKeyPairAt (paramsPtr + 232#64) dqP ourOpkKp ∗
         ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
         ptsTo (paramsPtr + 298#64) dqP pad6) ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa7 sa7) ∗ (ptsToUninit (ab 0) 672 ∗ emp))) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa7)
    refine Entails.trans ?_ (sepExists_intro _ sa7)
    refine pure_sepConj_intro_left
      ⟨by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega,
       by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega⟩ ?_
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad6)))
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hp304, hpad6⟩ Entails.rfl)))
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_left _
        (sepConj_mono_left _ (pure_sepConj_intro_left hpair64 Entails.rfl))))
    dsimp only [IdentityKeyAt]; sep_cancel

/-- Extract code and `.rodata` witnesses from `ProtocolInitBobSessionCtx`. -/
theorem initBobCtx_code {pl : LinkPlacement} {ctx : SepProp}
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl) :
    ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
  Entails.trans hbob (by unfold ProtocolInitBobSessionCtx; sep_cancel)

theorem initBobCtx_ro470 {pl : LinkPlacement} {ctx : SepProp}
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded cst16_off470Atom.bytes :=
  Entails.trans hbob (Entails.trans (by unfold ProtocolInitBobSessionCtx; sep_cancel)
    (roDataAtomLoaded_noRelocs (atom := cst16_off470Atom) (by decide) (by decide)))

theorem initBobCtx_ro490 {pl : LinkPlacement} {ctx : SepProp}
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes :=
  Entails.trans hbob (Entails.trans (by unfold ProtocolInitBobSessionCtx; sep_cancel)
    (roDataAtomLoaded_noRelocs (atom := cst16_off490Atom) (by decide) (by decide)))

theorem cst16_off470_eq_v1 :
    cst16_off470Atom.bytes =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 1#32)) := by
  decide

end BugInjection.Proofs.Computational.SynPqxdh.InitBobKit
