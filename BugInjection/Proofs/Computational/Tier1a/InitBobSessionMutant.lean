/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement2
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh2
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoInitBobSessionDecomp
import BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

/-!
# Parameterized `ratchet::initialize_bob_session` Bridge (`InitBobSessionMutant`)

Lifts ANY mutant `<Pqxdh as Handshake>::accept` contract (`pqxdhAcceptSpecOf`
parameterized over arbitrary `preDecapsOk` and `acceptEval`) through the
unchanged VDec decompilation `ProtoInitBobSessionDecomp` of
`libsignal_protocol::ratchet::initialize_bob_session`, yielding
`initializeBobSessionSpec` (`rfl`-identical to
`Cli.ExtDepsProtocol3.initializeBobSessionSpec`) without requiring
`ProtocolPlacementCore` or bundled `Protocol*Ctx` contexts.

Serves all four `Pqxdh::accept` mutants (`Bug03`, `SmallSubgroup`, `Bug02`,
`Bug31`).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow bupd_intro emp emp_sepConj ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsTo_append pure_sepConj_intro_left regsOwn
  sepConj_mono_left sepConj_mono_right sepExists_intro
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open GeneratedLean.VDec.ProtoInitBobSessionDecomp
open LibsignalBinary.Generated.Protocol (
  cst16_off470Atom cst16_off470AtomId cst16_off480Atom cst16_off480AtomId
  cst16_off490Atom cst16_off490AtomId
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (reloc_speVal_and_ne_neg2)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn KeyPairAt
  OptPendingKyberOwn OptPendingPreKeyOwn OptProtoChainOwn PrivateKeyAt
  ProtoChainData ProtoSessionData PublicKeyAt RustBoxSliceOwn RustVecU8Own
  SessionStructureOwn SignalProtocolErrorOwn SignalProtocolErrorValOwn
  VecProtoChainOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  sessionStateWithSenderChainSpec
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SpqrRawParamsOwn spqrInitialStateB2ACallSpec
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  HandshakeKeysAt OptKeyPairAt RecipientParamsOwn SessionStructureResultOwn
  initializeBobSessionSym pqxdhAcceptSym sessionStateWithSenderChainSym
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn initializeBobSessionAtom reaches_split_uninit
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed
  initBobPostAcceptSubStack initializeBobSessionSpec
  sampleNttStuckPost_absorb_frame step_atom_call26_enter
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  protoSessionNew sessionStateNewPhysNeed sessionStateNewSlotsNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open BugInjection.Proofs.Computational.Tier1a.VDecMutCommon (
  pack_rustVecU8_tight ptsTo_split32_2Q ptsTo_split_at
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  abiCallOk_conseq_bupd_ctx abiCallPostSret abiCallSpec abiCallSpecSret
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_sret
  calleeEntryOk_data calleeEntryOk_falsePre calleeEnvOfList irFnOkWith_abiSret2
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)

/-! ## 1. Parameterized `accept` / `initialize_bob_session` Evaluators & Specs -/

/-- Parameterized `AbiSpec` for `<Pqxdh as Handshake>::accept`, allowing any
mutant `preDecapsOk` predicate and `acceptRes` return value. -/
def pqxdhAcceptSpecOf (preDecapsOk : Bool)
    (acceptRes :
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
      (preDecapsOk = true → Kyber1024DecapsTerminates kpkSec) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn block sretPtr .full acceptRes ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

#derive_abi_frames pqxdhAcceptSpecOf

/-- Parameterized pure evaluator for `initialize_bob_session` given any
`acceptEval`. -/
def pqxdhBobEvalOf
    (acceptEval :
      PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 :=
      protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

/-! ## 2. Separation-Logic Helpers (Mirroring `Pqxdh4`) -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem hq_idem (w : BitVec 128) :
    word128OfBytesLE (leBytes128 w) 0 = w := by simp

private theorem split32_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) :=
  ptsTo_split32_2Q p .full bs h

private theorem split48_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have hcat : leBytes128 (word128OfBytesLE bs 0) ++
      (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) = bs := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (show (bs.drop 32).length ≤ 16 by simp [h]),
      show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [← hcat]
  repeat rw [ptsTo_append (by simp), AtomSep.Pure.leBytes128_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_spqr_params (p authPtr : BitVec 64)
    (pqrKey pad4 : List (BitVec 8)) (maxJump : BitVec 32)
    (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (haNe : authPtr ≠ 0#64) (haBnd : authPtr.toNat + 32 ≤ 2 ^ 64)
    (hpqr32 : pqrKey.length = 32) :
    (ptsToU64 p .full authPtr ∗
      ptsToU64 (p + 8#64) .full (BitVec.zeroExtend 64 (32#32 : BitVec 32)) ∗
      ptsToU32 (p + 16#64) .full maxJump ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE cst16_off470Atom.bytes 0)) ∗
      ptsTo (p + 36#64) .full pad4 ∗ ptsTo authPtr .full pqrKey) ⊢
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 1#32 := by
  rw [show leBytes128 (word128OfBytesLE cst16_off470Atom.bytes 0) =
        leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 1#32)) by decide,
    show BitVec.zeroExtend 64 (32#32 : BitVec 32) = BitVec.ofNat 64 pqrKey.length by
      rw [hpqr32]; rfl]
  repeat rw [ptsTo_append (by simp), AtomSep.Pure.leBytes32_length]
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hp, hpad4, haNe, by omega, by omega⟩, emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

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
    (hpqLe : pqState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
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
      ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x98#64) .full scTail ∗
      ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x100#64) .full ppkTail ∗
      ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x130#64) .full pkbTail ∗
      ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) ∗
      ptsTo oikBuf .full ourIk.serialize ∗ block oikBuf 33 ∗
      ptsTo tikBuf .full theirIk.serialize ∗ block tikBuf 33 ∗
      ptsTo rkBuf .full rk ∗ block rkBuf 32 ∗
      ptsTo ekBuf .full theirEk.serialize ∗ block ekBuf 33 ∗
      (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗
        ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
        block pqBuf pqCap)) ⊢
    SessionStructureOwn block base .full (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) := by
  have hsplit490 : ptsTo (base + 0x148#64) .full
      (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) =
      (ptsToU32 (base + 0x148#64) .full 4#32 ∗ ptsToU32 (base + 0x14c#64) .full 0#32 ∗
        ptsToU32 (base + 0x150#64) .full 0#32 ∗ ptsToU32 (base + 0x154#64) .full 0#32) := by
    rw [show leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0) =
      leBytes32 4#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) by decide]
    repeat rw [ptsTo_append (by simp), AtomSep.Pure.leBytes32_length]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [show leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0) =
        leBytes64 32#64 ++ leBytes64 0#64 by decide,
    AtomSep.Pure.leBytes128_append, hsplit490,
    ← ptsToU64_pair_eq (base + 0x40#64), ← ptsToU64_pair_eq (base + 0x78#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hoik := pack_rustVecU8_tight block base oikBuf ourIk.serialize 33
    (by omega) hoik33 (by decide) (by decide) hoikNe hoikBnd
  have htik := pack_rustVecU8_tight block (base + 0x18#64) tikBuf theirIk.serialize 33
    (by bv_omega) htik33 (by decide) (by decide) htikNe htikBnd
  have hrk := pack_rustVecU8_tight block (base + 0x30#64) rkBuf rk 32
    (by bv_omega) hrk32 (by decide) (by decide) hrkNe hrkBnd
  have hek := pack_rustVecU8_tight block (base + 0x60#64) ekBuf theirEk.serialize 33
    (by bv_omega) hek33 (by decide) (by decide) hekNe hekBnd
  have hrc : (ptsToU64 (base + 0x48#64) .full 0#64 ∗ ptsToU64 (base + 0x50#64) .full 8#64 ∗
      ptsToU64 (base + 0x58#64) .full 0#64) ⊢ VecProtoChainOwn block (base + 0x48#64) .full [] := by
    dsimp only [VecProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide,
      by decide, by decide⟩, emp_sepConj]; sep_perm
  have hpq : (ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (base + 0x80#64) .full pqBuf ∗
      ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 pqState.length) ∗
      (if pqCap = 0 then emp else ptsTo pqBuf .full pqState ∗
        ptsToUninit (pqBuf + BitVec.ofNat 64 pqState.length) (pqCap - pqState.length) ∗
        block pqBuf pqCap)) ⊢ RustVecU8Own block (base + 0x78#64) .full pqState := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]; sep_perm
  have hnone : ∀ (p : BitVec 64) (sz : Nat) (tl : List (BitVec 8)),
      p.toNat + sz ≤ 2 ^ 64 → tl.length = sz - 8 →
      (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tl) ⊢
        (∃ₛ t : List (BitVec 8), ⌜p.toNat + sz ≤ 2 ^ 64 ∧ t.length = sz - 8⌝ ∗
          ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t) := by
    intro p sz tl hp htl
    refine Entails.trans ?_ (sepExists_intro _ tl)
    exact pure_sepConj_intro_left ⟨hp, htl⟩ Entails.rfl
  have hsc : (ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x98#64) .full scTail) ⊢
      OptProtoChainOwn block (base + 0x90#64) .full none := by
    simpa only [OptProtoChainOwn, BitVec.add_assoc, BitVec.reduceAdd] using
      hnone (base + 0x90#64) 104 scTail (by bv_omega) hscTail
  have hppk : (ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x100#64) .full ppkTail) ⊢
      OptPendingPreKeyOwn block (base + 0xf8#64) .full none := by
    simpa only [OptPendingPreKeyOwn, BitVec.add_assoc, BitVec.reduceAdd] using
      hnone (base + 0xf8#64) 48 ppkTail (by bv_omega) hppkTail
  have hpkb : (ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x130#64) .full pkbTail) ⊢
      OptPendingKyberOwn block (base + 0x128#64) .full none := by
    simpa only [OptPendingKyberOwn, BitVec.add_assoc, BitVec.reduceAdd] using
      hnone (base + 0x128#64) 32 pkbTail (by bv_omega) hpkbTail
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hoik htik hrk hek
  dsimp only [SessionStructureOwn, protoSessionNew]
  rw [show (4#8 : BitVec 8).zeroExtend 32 = 4#32 from rfl, pure_eq_emp hbase344, emp_sepConj]
  sep_rw [hoik, htik, hrk, hrc, hek, hpq, hsc, hppk, hpkb]; sep_cancel

private theorem csinv_maxJump (selfSess : Bool) :
    (if ConditionHolds .EQ
        (AtomSep.subPState (BitVec.zeroExtend 32 (if selfSess then 1#8 else 0#8)) 0#32)
      then 25000#32 else ~~~0#32) =
    (if selfSess then 0xffffffff#32 else 25000#32) := by
  cases selfSess <;> decide

/-! ## 3. Parameterized `initialize_bob_session_mutant_ok` -/

private structure InitBobCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  preDecapsOk :
    IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → Option KeyPair → Bool
  acceptEval :
    PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → List (BitVec 8) → Option KeyPair →
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))
  spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)
  m : MallocngIface onExit pl
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
  ourRatchetKpPtr : BitVec 64
  dqP : Dfrac
  dqCt : Dfrac
  dqRkp : Dfrac
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  ourSpkKp : KeyPair
  theirIk : IdentityKey
  theirEk : PublicKey
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  ctBs : List (BitVec 8)
  ourOpkKp : Option KeyPair
  selfSess : Bool
  ourRatchetKp : KeyPair
  physAvail : Nat
  slotsAvail : Nat
  physNeed : Nat
  slotsNeed : Nat
  stackNeed : Nat
  acceptPhysNeed : Nat
  acceptSlotsNeed : Nat
  acceptStackNeed : Nat

private abbrev InitBobCtx.preOk {onExit pl} (c : InitBobCtx onExit pl) : Bool :=
  c.preDecapsOk c.ourIk c.ourIdSk c.ourSpkKp c.theirIk c.theirEk c.ctBs c.ourOpkKp

private abbrev InitBobCtx.accRes {onExit pl} (c : InitBobCtx onExit pl) :=
  c.acceptEval c.ourIdSk c.ourSpkKp c.theirIk c.theirEk c.kpkSec c.ctBs c.ourOpkKp

private abbrev InitBobCtx.roCtx {onExit pl} (_ : InitBobCtx onExit pl) : SepProp :=
  ptsTo (pl.atomAddr cst16_off470AtomId) .discarded cst16_off470Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes

private abbrev InitBobCtx.spqrSpec {onExit pl} (c : InitBobCtx onExit pl)
    (pPtr aPtr sretP : BitVec 64) (dqP' dqA : Dfrac) (unauth : Bool)
    (aKey : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  spqrInitialStateB2ACallSpec c.spqrInitB2A c.m.Heap c.m.Block
    (65536 + Nat.max c.m.mallocStackNeed c.m.reallocStackNeed) 1572864 384
    pPtr aPtr sretP dqP' dqA unauth aKey pa sa

private abbrev InitBobCtx.wscSpec {onExit pl} (c : InitBobCtx onExit pl)
    (sretP selfP kpP ckP : BitVec 64) (dqKp : Dfrac) (sd : ProtoSessionData)
    (kp : KeyPair) (ck : ChainKey) (pa sa : Nat) : AbiSpec :=
  sessionStateWithSenderChainSpec c.m.Heap c.m.Block sretP selfP kpP ckP
    dqKp .full sd kp ck pa sa sessionStateWithSenderChainPhysNeed
    sessionStateWithSenderChainSlotsNeed (sessionStateWithSenderChainStackNeed c.m)

private abbrev InitBobCtx.accSpec {onExit pl} (c : InitBobCtx onExit pl)
    (sretAccP : BitVec 64) : AbiSpec :=
  pqxdhAcceptSpecOf c.preOk c.accRes c.m.Heap c.m.Block sretAccP c.paramsPtr c.ctBoxPtr
    c.dqP c.dqCt c.ourIk c.ourIdSk c.ourSpkKp c.theirIk c.theirEk c.kpkPub c.kpkSec c.ctBs
    c.ourOpkKp c.selfSess c.physAvail c.slotsAvail c.acceptPhysNeed c.acceptSlotsNeed
    c.acceptStackNeed

private abbrev InitBobCtx.spec {onExit pl} (c : InitBobCtx onExit pl) : AbiSpec :=
  initializeBobSessionSpec c.m.Heap c.m.Block c.preDecapsOk
    (pqxdhBobEvalOf c.acceptEval c.spqrInitB2A) c.sretPtr c.paramsPtr c.ctBoxPtr
    c.ourRatchetKpPtr c.dqP c.dqCt c.dqRkp c.ourIk c.ourIdSk c.ourSpkKp c.theirIk c.theirEk
    c.kpkPub c.kpkSec c.ctBs c.ourOpkKp c.selfSess c.ourRatchetKp
    c.physAvail c.slotsAvail c.physNeed c.slotsNeed c.stackNeed

private abbrev InitBobCtx.specC {onExit pl} (c : InitBobCtx onExit pl) : AbiSpec :=
  { stackNeed := c.spec.stackNeed
    pre := fun rb => c.roCtx ∗ c.spec.pre rb
    post := fun rb rb' => |==> c.spec.post rb rb' }

private def InitBobCtx.callees {onExit pl} (c : InitBobCtx onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoInitBobSessionMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec c.m.Heap c.m.Block pa sa c.m.mallocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ p a sr u k pa sa, s = abiCallSpecSret 1 0 (c.spqrSpec p a sr .full .full u k pa sa),
    fun s => ∃ sr sl kp ck dq sd rk cky pa sa, s = abiCallSpecSret 3 0 (c.wscSpec sr sl kp ck dq sd rk cky pa sa),
    fun s => ∃ pkPtr pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec c.m pkPtr c.dqP pk pa sa),
    fun _ => False,
    fun s => ∃ sr, s = abiCallSpecSret 1 0 (c.accSpec sr),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private abbrev InitBobCtx.st {onExit pl} (c : InitBobCtx onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (blk : Nat) (args : List VDec.IR.Val)
    (P : SepProp) : Prop :=
  let a := [.i64 c.sretPtr, .i64 c.paramsPtr, .i64 c.ourRatchetKpPtr]
  IRReaches protoInitBobSessionIR c.callees ab
    (fun rv => abiCallPostSret c.specC a 0 rv ∗ (ptsToUninit (ab 0) 672 ∗ emp))
    blk args P (tailPost := abiCallPostSret c.specC a 0)

local macro "ir_ser_pk" m:term "," pkPtr:term "," dqP:term "," pk:term ","
    pa:term "," sa:term "," bufVar:ident "," h33:ident "," hNe:ident "," hBnd:ident : tactic =>
  `(tactic| (
    ir_call (publicKeySerializeSpec $m:term $pkPtr:term $dqP:term $pk:term $pa:term $sa:term)
      with $bufVar:ident pkLen
    swap; · exact ⟨rfl, by omega, by omega⟩
    dsimp only [BoxSliceRegsOwn]
    have $h33:ident : ($pk:term).serialize.length = 33 := by
      simp [PublicKey.serialize, ($pk:term).bytes.toList_length]
    ir_pure_left ⟨_, $hNe:ident, $hBnd:ident, hLen⟩
    rw [$h33:ident] at $hBnd:ident hLen ⊢
    simp only [show ¬(33 = 0) by decide, ↓reduceIte]; subst pkLen))

private theorem init_bob_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (c : InitBobCtx onExit pl) (subStack : Nat)
    (hnoVenAll : ∀ off, pl.veneerAt initializeBobSessionAtom.id off = none)
    (rt : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ c.m.Ctx)
    (hspqr_init : ∀ p a sr dqP' dqA u k pa sa,
      AbiCallOk onExit (pl.symAddr "_RNvCs9vWyNfiRYgx_4spqr13initial_state") ctx
        (c.spqrSpec p a sr dqP' dqA u k pa sa))
    (hwsc_ok : ∀ sr sl kp ck dqKp sd rk cky pa sa,
      AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
        (c.wscSpec sr sl kp ck dqKp sd rk cky pa sa))
    (hpkSer_ok : ∀ pkP pk pa sa,
      AbiCallOk onExit
        (pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize")
        ctx (publicKeySerializeSpec c.m pkP c.dqP pk pa sa))
    (haccept_ok : ∀ sr, AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx (c.accSpec sr))
    (hsub : c.acceptStackNeed.max (initBobPostAcceptSubStack c.m) ≤ subStack) :
    VDec.Lift.CalleeAbiEnv onExit initializeBobSessionAtom pl ctx subStack
      protoInitBobSessionMachCFG.symSigs c.callees protoInitBobSessionMachCFG.sretSyms := by
  have hnoVen : ∀ {t : AtomSep.ObjLink.TargetRef} (r : AtomSep.ObjLink.RelocSite),
      r ∈ initializeBobSessionAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = t → pl.veneerAt initializeBobSessionAtom.id r.offset = none :=
    fun r hr hk ht => protoInitBobSession_noVen pl (fun off _ => hnoVenAll off) r hr hk ht
  have hsub_acc : c.acceptStackNeed ≤ subStack := Nat.le_trans (Nat.le_max_left _ _) hsub
  have hsub_post : initBobPostAcceptSubStack c.m ≤ subStack := Nat.le_trans (Nat.le_max_right _ _) hsub
  have hsub_spqr : 65536 + Nat.max c.m.mallocStackNeed c.m.reallocStackNeed ≤ subStack :=
    Nat.le_trans (Nat.le_max_left _ _) hsub_post
  have hsub_wsc : sessionStateWithSenderChainStackNeed c.m ≤ subStack :=
    Nat.le_trans (Nat.le_max_right _ _) hsub_post
  have hsub_pkser : 32 + c.m.mallocStackNeed ≤ subStack := by
    have hm' := Nat.le_trans
      (Nat.add_le_add_left (Nat.le_max_left c.m.mallocStackNeed c.m.reallocStackNeed) 65536) hsub_spqr
    omega
  exact calleeAbiEnv_ofList fun i _ h => match i with
    | 0 => by
      cases h; exact calleeEntryOk_abi rfl hnoVen
        fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [rdlAllocSpec]; omega, rt.rust_alloc_ok c.m pa sa hrt hm⟩
    | 1 => by
      cases h; exact calleeEntryOk_abi rfl hnoVen
        fun _ hs => ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec]; omega, rt.rust_no_alloc_shim_ok hrt⟩
    | 2 => by
      cases h; exact calleeEntryOk_abi_sret rfl hnoVen
        fun _ ⟨p, a, sr, u, k, pa, sa, hs⟩ => ⟨_, hs, {},
          by dsimp [InitBobCtx.spqrSpec, spqrInitialStateB2ACallSpec]; omega,
          hspqr_init p a sr .full .full u k pa sa⟩
    | 3 => by
      cases h; exact calleeEntryOk_abi_sret rfl hnoVen
        fun _ ⟨sr, sl, kp, ck, dq, sd, rk, cky, pa, sa, hs⟩ =>
          ⟨_, hs, {}, by dsimp [InitBobCtx.wscSpec, sessionStateWithSenderChainSpec]; omega,
            hwsc_ok sr sl kp ck dq sd rk cky pa sa⟩
    | 4 => by
      cases h; exact calleeEntryOk_abi rfl hnoVen
        fun _ ⟨pkP, pk, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [publicKeySerializeSpec]; omega, hpkSer_ok pkP pk pa sa⟩
    | 5 | 9 => by cases h; exact calleeEntryOk_falsePre fun _ hf => False.elim hf
    | 6 => by
      cases h; exact calleeEntryOk_abi_sret rfl hnoVen
        fun _ ⟨sr, hs⟩ => ⟨_, hs, {}, by dsimp [InitBobCtx.accSpec, pqxdhAcceptSpecOf]; omega, haccept_ok sr⟩
    | 7 | 8 | 10 | 11 | 12 => by cases h; exact calleeEntryOk_data
    | _ + 13 => by cases h

private theorem init_bob_ok_branch {onExit pl} (c : InitBobCtx onExit pl)
    (ab : VDec.IR.AllocaId → BitVec 64) (rk pqrKey : List (BitVec 8)) (ck : ChainKey)
    (pa1 sa1 : Nat)
    (hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64) (hab0_al : (ab 0).toNat % 16 = 0)
    (hsretAl : c.sretPtr.toNat % 8 = 0) (hsret344 : c.sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hphys : c.physNeed ≤ c.physAvail) (hslots : c.slotsNeed ≤ c.slotsAvail)
    (hpn : c.acceptPhysNeed + initBobPostAcceptPhysNeed ≤ c.physNeed)
    (hsln : c.acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ c.slotsNeed)
    (hpa1_lo : c.physAvail - c.acceptPhysNeed ≤ pa1) (hsa1_lo : c.slotsAvail - c.acceptSlotsNeed ≤ sa1)
    (hrk32 : rk.length = 32) (hpqr32 : pqrKey.length = 32)
    (hacc : c.accRes = .ok (rk, ck, pqrKey)) :
    c.st ab 2 [.i64 c.paramsPtr, .i64 c.sretPtr, .i64 c.ourRatchetKpPtr]
      (c.roCtx ∗ ptsToUninit (ab 0) 280 ∗ ptsToUninit (ab 0 + 384#64) 288 ∗
        ptsToUninit c.sretPtr 344 ∗ ptsToU32 (ab 0 + 280#64) .full 0#32 ∗
        ptsTo (ab 0 + 284#64) .full rk ∗ ptsTo (ab 0 + 316#64) .full pqrKey ∗
        ptsTo (ab 0 + 348#64) .full (keyToBytes32 ck.key) ∗
        ptsToU32 (ab 0 + 380#64) .full ck.index ∗
        RecipientParamsOwn c.m.Block c.paramsPtr c.ctBoxPtr c.dqP
          c.ourIk c.ourIdSk c.ourSpkKp c.theirIk c.theirEk c.kpkPub c.kpkSec c.ourOpkKp c.selfSess ∗
        RustBoxSliceOwn c.m.Block c.ctBoxPtr c.dqCt c.ctBs ∗
        KeyPairAt c.ourRatchetKpPtr c.dqRkp c.ourRatchetKp ∗ c.m.Heap pa1 sa1) := by
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hsym7 : c.callees.symAddr 7 = pl.atomAddr cst16_off470AtomId := by
    simp [InitBobCtx.callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoInitBobSessionMachCFG]
  have hsym11 : c.callees.symAddr 11 = pl.atomAddr cst16_off480AtomId := by
    simp [InitBobCtx.callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoInitBobSessionMachCFG]
  have hsym12 : c.callees.symAddr 12 = pl.atomAddr cst16_off490AtomId := by
    simp [InitBobCtx.callees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoInitBobSessionMachCFG]
  dsimp only [InitBobCtx.st, InitBobCtx.roCtx]
  ir_sep_rw [split32_16 hrk32, split32_16 hpqr32, split32_16 hck32]
  simp only [BitVec.add_assoc]
  ir_alloca_split (ab 0), [32, 32, 32, 4, 12, 32, 32, 4, 12, 32, 56]
  dsimp only [RecipientParamsOwn, IdentityKeyPairAt]
  ir_exists pad6; ir_pure_left ⟨hp304, hpad6⟩; ir_pure_left hpair64
  ir_blk protoInitBobSession_ir_2
  rw [hsym7]; ir_steps
  simp only [hq_idem, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_sep_rw [(split32_16 (p := ab 0) hrk32).symm,
    (split32_16 (p := ab 0 + 112#64) hrk32).symm,
    (split32_16 (p := ab 0 + 144#64) hck32).symm,
    (split32_16 (p := ab 0 + 192#64) hpqr32).symm]
  ir_alloca_reclaim (ab 0), 32, [32]
  set p316 := leBytes128 (word128OfBytesLE pqrKey 0)
  have hp316_split := ptsTo_split_at (ab 0 + 316#64) .full p316 4 (by simp [p316]) (by simp [p316])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp316_split
  have hp316_4 : (p316.take 4).length = 4 := by simp [p316]
  have hp316_12 : (p316.drop 4).length = 12 := by simp [p316]
  ir_sep_rw [hp316_split,
    show ptsToU32 (ab 0 + 380#64) .full ck.index = ptsTo (ab 0 + 380#64) .full (leBytes32 ck.index) from rfl]
  ir_alloca_reclaim (ab 0 + 320#64), 64, [12, 16, 16, 16, 4]
  rw [csinv_maxJump c.selfSess, show BitVec.ofInt 64 192 = 192#64 from rfl]
  have hpack_spqr := pack_spqr_params (ab 0 + 280#64) (ab 0 + 192#64) pqrKey
    (p316.take 4) (if c.selfSess then 0xffffffff#32 else 25000#32)
    (by bv_omega) hp316_4 (by bv_omega) (by bv_omega) hpqr32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_spqr
  ir_sep_apply hpack_spqr
  ir_call (abiCallSpecSret 1 0 (spqrInitialStateB2ACallSpec c.spqrInitB2A
    c.m.Heap c.m.Block (65536 + Nat.max c.m.mallocStackNeed c.m.reallocStackNeed)
    1572864 384 (ab 0 + 280#64) (ab 0 + 192#64) (ab 0) .full .full
    c.selfSess pqrKey pa1 sa1))
  swap
  · exact ⟨by bv_omega, by bv_omega, hpqr32, by bv_omega, by bv_omega,
      by bv_omega, by dsimp only [initBobPostAcceptPhysNeed] at hpn; omega,
      by dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega⟩
  ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2_lo, hsa2_lo⟩
  ir_steps
  ir_branch hb2; swap; · exfalso; simp at hb2
  dsimp only [RustVecU8Own]
  ir_exists pqCap; ir_exists pqBuf; ir_pure_left ⟨_, hpqLe, hpq63, hpqNe, hpqBnd⟩
  have hpq_pair : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (ab 0 + 16#64) .full pqBuf) =
      ptsTo (ab 0 + 8#64) .full (leBytes128 (pqBuf ++ BitVec.ofNat 64 pqCap)) := by
    rw [AtomSep.Pure.leBytes128_append, ← ptsToU64_pair_eq (ab 0 + 8#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hpq_pair]
  set pqState := c.spqrInitB2A c.selfSess pqrKey
  ir_blk protoInitBobSession_ir_4
  simp only [hq_idem]
  ir_alloca_reclaim (ab 0 + 24#64), 8, [8]
  dsimp only [IdentityKeyAt]
  have hpa2_bd : sessionStateNewPhysNeed + sessionStateWithSenderChainPhysNeed ≤ pa2 := by
    dsimp only [initBobPostAcceptPhysNeed] at hpn; omega
  have hsa2_bd : sessionStateNewSlotsNeed + sessionStateWithSenderChainSlotsNeed ≤ sa2 := by
    dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega
  have hssn_p : sessionStateNewPhysNeed = 3 * mallocPhysCost 33 + mallocPhysCost 32 := rfl
  have hssn_s : sessionStateNewSlotsNeed = 3 * mallocSlotsCost 33 + mallocSlotsCost 32 := rfl
  ir_ser_pk c.m, c.paramsPtr, c.dqP, c.ourIk.publicKey, pa2, sa2, oikBuf, hoik33, hoikNe, hoikBnd
  ir_steps
  ir_ser_pk c.m, (c.paramsPtr + 128#64), c.dqP, c.theirIk.publicKey,
    (pa2 - mallocPhysCost 33), (sa2 - mallocSlotsCost 33), tikBuf, htik33, htikNe, htikBnd
  ir_steps; ir_call rustNoAllocShimSpec
  ir_steps
  set pa4 := pa2 - mallocPhysCost 33 - mallocPhysCost 33
  set sa4 := sa2 - mallocSlotsCost 33 - mallocSlotsCost 33
  ir_call (rdlAllocSpec c.m.Heap c.m.Block pa4 sa4 c.m.mallocStackNeed) with rkBuf
  swap
  · exact ⟨by decide, by decide, by decide, by decide,
      by change mallocPhysCost 32 ≤ pa4; dsimp only [pa4]; omega,
      by change mallocSlotsCost 32 ≤ sa4; dsimp only [sa4]; omega⟩
  ir_pure_left ⟨hrkNe, _, _, hrkBnd⟩
  rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hrkBnd ⊢
  ir_steps; ir_branch hoom; · exfalso; simp [hrkNe] at hoom
  dsimp only [SpqrRawParamsOwn]
  ir_exists spPad4; ir_pure_left ⟨_, hspPad4, _, _, _⟩
  simp only [BitVec.add_assoc]
  ir_alloca_reclaim (ab 0 + 192#64), 32, [32]
  ir_alloca_reclaim (ab 0 + 280#64), 392, [8, 8, 4, 4, 4, 4, 4, 4, 64, 288]
  ir_alloca_split (ab 0 + 280#64),
    [16, 16, 16, 16, 16, 16, 16, 8, 16, 16, 96, 8, 40, 8, 24, 16, 48]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [split32_16 (p := ab 0 + 112#64) hrk32]
  simp only [BitVec.add_assoc]
  ir_blk protoInitBobSession_ir_5
  set pa5 := pa4 - mallocPhysCost 32; set sa5 := sa4 - mallocSlotsCost 32
  ir_ser_pk c.m, (c.paramsPtr + 160#64), c.dqP, c.theirEk, pa5, sa5, ekBuf, hek33, hekNe, hekBnd
  ir_steps; rw [hsym11, hsym12]
  have hw64_idem : ∀ w : BitVec 64, word64OfBytesLE (leBytes64 w) 0 = w := fun _ => by simp
  simp only [hq_idem, hw64_idem, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_sep_rw [(split32_16 (p := rkBuf) hrk32).symm]
  ir_materialize_uninit (ab 0 + 432#64), scTail, hscTail
  ir_materialize_uninit (ab 0 + 536#64), ppkTail, hppkTail
  ir_materialize_uninit (ab 0 + 584#64), pkbTail, hpkbTail
  have hpack_s := pack_sd0 (block := c.m.Block) (base := ab 0 + 280#64)
    (oikBuf := oikBuf) (tikBuf := tikBuf) (rkBuf := rkBuf) (ekBuf := ekBuf)
    (pqBuf := pqBuf) (pqCap := pqCap) (ourIk := c.ourIk) (theirIk := c.theirIk)
    (rk := rk) (theirEk := c.theirEk) (pqState := pqState) (scTail := scTail)
    (ppkTail := ppkTail) (pkbTail := pkbTail) (by bv_omega)
    hoik33 hoikNe hoikBnd htik33 htikNe htikBnd hrk32 hrkNe hrkBnd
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
  set pa6 := pa5 - mallocPhysCost 33; set sa6 := sa5 - mallocSlotsCost 33
  ir_call (abiCallSpecSret 3 0 (sessionStateWithSenderChainSpec c.m.Heap c.m.Block
    c.sretPtr (ab 0 + 280#64) c.ourRatchetKpPtr (ab 0 + 144#64) c.dqRkp .full
    (protoSessionNew 4#8 c.ourIk c.theirIk rk c.theirEk pqState) c.ourRatchetKp ck
    pa6 sa6 sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
    (sessionStateWithSenderChainStackNeed c.m)))
  swap
  · exact ⟨rfl, by bv_omega, rfl, by bv_omega, hsretAl, hsret344,
      by dsimp only [pa6, pa5, pa4, initBobPostAcceptPhysNeed, sessionStateNewPhysNeed] at hpn ⊢; omega,
      by dsimp only [sa6, sa5, sa4, initBobPostAcceptSlotsNeed, sessionStateNewSlotsNeed] at hsln ⊢; omega⟩
  ir_exists pa7; ir_exists sa7; ir_pure_left ⟨hpa7_lo, hsa7_lo⟩
  ir_steps
  dsimp only [ChainKeyAt]; ir_pure_left _
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  rw [show ptsToU32 (ab 0 + 96#64) .full ck.index = ptsTo (ab 0 + 96#64) .full (leBytes32 ck.index) from rfl,
    show ptsToU32 (ab 0 + 176#64) .full ck.index = ptsTo (ab 0 + 176#64) .full (leBytes32 ck.index) from rfl]
  ir_alloca_reclaim (ab 0), 672,
    [16, 8, 8, 16, 16, 16, 16, 4, 12, 16, 16, 32, 4, 12, 32, 56, 344, 48]
  ir_blk protoInitBobSession_ir_6
  dsimp only [abiCallPostSret, InitBobCtx.specC, InitBobCtx.spec, initializeBobSessionSpec,
    pqxdhBobEvalOf]
  dsimp only [InitBobCtx.accRes] at hacc; rw [hacc]
  dsimp only [SessionStructureResultOwn, RecipientParamsOwn, IdentityKeyPairAt, IdentityKeyAt]
  refine Entails.trans ?_ (sepConj_mono_left _ (bupd_intro _))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa7))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa7))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
    ⟨by dsimp only [pa6, pa5, pa4, initBobPostAcceptPhysNeed, sessionStateNewPhysNeed] at hpa7_lo hpn ⊢; omega,
     by dsimp only [sa6, sa5, sa4, initBobPostAcceptSlotsNeed, sessionStateNewSlotsNeed] at hsa7_lo hsln ⊢; omega⟩
    Entails.rfl))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _
    (sepExists_intro _ pad6))))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hp304, hpad6⟩ Entails.rfl))))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _
    (sepConj_mono_left _ (pure_sepConj_intro_left hpair64 Entails.rfl)))))
  sep_cancel

/-- Parameterized `AbiCallOk` for `ratchet::initialize_bob_session` requiring
only the exact code/rodata atoms and callee contracts it uses (zero bundled
`Protocol*Ctx` or `ProtocolPlacementCore` dependencies). -/
theorem initialize_bob_session_mutant_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (preDecapsOk :
      IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval :
      PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64)
    (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (hinitSym : pl.symAddr initializeBobSessionSym =
      pl.atomAddr initializeBobSessionAtom.id)
    (hnoVenAll : ∀ off, pl.veneerAt initializeBobSessionAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl)
    (hro470 : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded
      cst16_off470Atom.bytes)
    (hro480 : ctx ⊢ ptsTo (pl.atomAddr cst16_off480AtomId) .discarded
      cst16_off480Atom.bytes)
    (hro490 : ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded
      cst16_off490Atom.bytes)
    (rt : RuntimeSatisfiesModule pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr_init : ∀ pPtr aPtr sretP dqP' dqA unauth aKey pa sa,
      AbiCallOk onExit (pl.symAddr "_RNvCs9vWyNfiRYgx_4spqr13initial_state") ctx
        (spqrInitialStateB2ACallSpec spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          pPtr aPtr sretP dqP' dqA unauth aKey pa sa))
    (hwsc_ok : ∀ sretP selfP kpP ckP dqKp sd kp ck pa sa,
      AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
        (sessionStateWithSenderChainSpec m.Heap m.Block sretP selfP kpP ckP
          dqKp .full sd kp ck pa sa
          sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
          (sessionStateWithSenderChainStackNeed m)))
    (hpkSer_ok : ∀ pkP pk pa sa,
      AbiCallOk onExit
        (pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize")
        ctx (publicKeySerializeSpec m pkP dqP pk pa sa))
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpecOf
          (preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp)
          (acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp)
          m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp
          selfSess physAvail slotsAvail acceptPhysNeed acceptSlotsNeed
          acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤
      stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block preDecapsOk
        (pqxdhBobEvalOf acceptEval spqrInitB2A)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [hinitSym]
  let c : InitBobCtx onExit pl :=
    { preDecapsOk, acceptEval, spqrInitB2A, m, sretPtr, paramsPtr, ctBoxPtr, ourRatchetKpPtr,
      dqP, dqCt, dqRkp, ourIk, ourIdSk, ourSpkKp, theirIk, theirEk, kpkPub, kpkSec, ctBs,
      ourOpkKp, selfSess, ourRatchetKp, physAvail, slotsAvail, physNeed, slotsNeed, stackNeed,
      acceptPhysNeed, acceptSlotsNeed, acceptStackNeed }
  refine abiCallOk_conseq_bupd_ctx (spec := c.specC) (Nat.le_refl _)
    (fun _ => by
      have hro : ctx ⊢ c.roCtx :=
        Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
          (AtomSep.sepConj_mono hro470
            (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
              (AtomSep.sepConj_mono hro480 hro490)))
      exact Entails.trans (sepConj_mono_left _ hro) Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  let subStack := stackNeed - 768
  have hcallees := init_bob_callees_ok c subStack
    hnoVenAll rt hrt hm hspqr_init hwsc_ok hpkSer_ok haccept_ok (by dsimp only [c, subStack]; omega)
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    initializeBobSessionAtom protoInitBobSessionMachCFG protoInitBobSessionHints
    protoInitBobSessionIR c.callees c.specC 2 0 subStack hcode
    protoInitBobSession_decompiled protoInitBobSession_all64 rfl rfl rfl
    (by dsimp [InitBobCtx.specC, InitBobCtx.spec, initializeBobSessionSpec, protoInitBobSessionHints, subStack, c]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by
      have hpost : 65536 ≤ initBobPostAcceptSubStack m :=
        Nat.le_trans (Nat.le_add_right 65536 _) (Nat.le_max_left _ _)
      have hle : 65536 ≤ Nat.max acceptStackNeed (initBobPostAcceptSubStack m) :=
        Nat.le_trans hpost (Nat.le_max_right _ _)
      dsimp only [subStack]; omega))
  refine irFnOkWith_abiSret2 fun ab sretA a0 a1 hab => ?_
  have hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64 := by
    have h := (hab.1 0 672 (by simp [protoInitBobSessionIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_al : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  rw [show VDec.IR.allocasUninit ab protoInitBobSessionIR.allocas 0 =
      ptsToUninit (ab 0) 672 ∗ emp from rfl]
  dsimp only [InitBobCtx.specC, InitBobCtx.spec, initializeBobSessionSpec, InitBobCtx.roCtx, c]
  ir_pure_left ⟨hsret_eq, ha0_eq, ha1_eq, hsretAl, hsret344, hterm, _, hphys, hslots⟩
  subst sretA a0 a1
  ir_alloca_split (ab 0), [280, 104, 288]
  ir_blk protoInitBobSession_ir_0
  ir_call (abiCallSpecSret 1 0 (pqxdhAcceptSpecOf c.preOk c.accRes m.Heap m.Block
    (ab 0 + 280#64) paramsPtr ctBoxPtr dqP dqCt ourIk ourIdSk ourSpkKp theirIk
    theirEk kpkPub kpkSec ctBs ourOpkKp selfSess physAvail slotsAvail
    acceptPhysNeed acceptSlotsNeed acceptStackNeed))
  swap
  · exact ⟨by bv_omega, rfl, by bv_omega, by bv_omega, hterm, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1_lo, hsa1_lo⟩
  dsimp only [InitBobCtx.accRes, c]
  cases hacc : acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | error err =>
    dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
    ir_exists pad4; ir_exists pad48; ir_pure_left ⟨_, hpad4, hpad48⟩
    ir_exists rv; ir_pure_left hrvMatch
    ir_steps
    ir_branch hb0; · exfalso; simp at hb0
    ir_sep_apply (reloc_speVal_and_ne_neg2 m.Block rv
      (ab 0 + 280#64 + 8#64) (sretPtr + 8#64) (by bv_omega))
    ir_exists errBs; ir_pure_left ⟨herrBsLen, _⟩
    ir_sep_rw [split48_16 herrBsLen]
    ir_alloca_split (ab 0), [4, 16, 16, 16, 228]
    ir_alloca_split sretPtr, [8, 16, 16, 16, 288]
    ir_blk protoInitBobSession_ir_1
    simp only [hq_idem, BitVec.add_assoc]
    have hre48 :
        (ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
          ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE errBs 16)) ∗
          ptsTo (sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE errBs 32))) =
        ptsTo (sretPtr + 8#64) .full errBs := by
      rw [split48_16 herrBsLen]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hre48]
    ir_sep_apply (AtomSep.sepImp_mp (ptsTo (sretPtr + 8#64) .full errBs)
      (SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv))
    ir_materialize_uninit (sretPtr + 56#64), tail288, htail288
    ir_alloca_reclaim (ab 0), 672
    ir_blk protoInitBobSession_ir_6
    dsimp only [abiCallPostSret, pqxdhBobEvalOf]; rw [hacc]
    dsimp only [SessionStructureResultOwn, SignalProtocolErrorOwn]
    refine Entails.trans ?_ (sepConj_mono_left _ (bupd_intro _))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa1))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa1))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ tail288)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hsret344, htail288⟩ Entails.rfl)))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ rv)))))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hrvMatch Entails.rfl)))))
    dsimp only [vecNoneNicheWord]; sep_cancel
  | ok keys =>
    rcases keys with ⟨rk, ck, pqrKey⟩
    dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt]
    ir_pure_left _; ir_pure_left ⟨_, hrk32, hpqr32⟩; ir_pure_left _
    ir_steps
    ir_branch hb0; swap; · exfalso; simp at hb0
    exact IRReaches.conseq (by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.rfl)
      (init_bob_ok_branch c ab rk pqrKey ck pa1 sa1 hab0_bnd hab0_al hsretAl hsret344
        hphys hslots hpn hsln hpa1_lo hsa1_lo hrk32 hpqr32 hacc)

/-! ## 4. Parameterized `initialize_bob_session_mutant_stuck` -/

/-- Parameterized `SampleNttStuckPost` divergence propagation for
`initialize_bob_session`, taking only `CodeAtomLoaded initializeBobSessionAtom`
and an arbitrary mutant `preDecapsOk` + `haccept_stuck` (zero bundled
`Protocol*Ctx` dependencies). -/
theorem initialize_bob_session_mutant_stuck {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (preDecapsOk :
      IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (m : MallocngIface onExit pl)
    (hinitSym : pl.symAddr initializeBobSessionSym =
      pl.atomAddr initializeBobSessionAtom.id)
    (hnoVen34 : pl.veneerAt initializeBobSessionAtom.id 0x34 = none)
    (hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (callPhys callSlots callStack : Nat)
    (hpn : acceptPhysNeed ≤ callPhys := by omega)
    (hsln : acceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + acceptStackNeed ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64)
    (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (haccept_stuck :
      ∀ (rbAcc : MachineRegs) (sretAccPtr : BitVec 64) (capAcc : Nat),
        rbAcc.sp.toNat % 16 = 0 → acceptStackNeed ≤ capAcc →
        rbAcc.x8 = sretAccPtr → rbAcc.x0 = paramsPtr →
        sretAccPtr.toNat % 8 = 0 → sretAccPtr.toNat + 104 ≤ 2 ^ 64 →
        preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp =
          true →
        ¬ Kyber1024DecapsTerminates kpkSec →
        acceptPhysNeed ≤ physAvail → acceptSlotsNeed ≤ slotsAvail →
        Reaches onExit (pl.symAddr pqxdhAcceptSym)
          (ctx ∗ regsOwn rbAcc ∗ StackBelow rbAcc.sp capAcc ∗
            ptsToUninit sretAccPtr 104 ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
              selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            m.Heap physAvail slotsAvail)
          (SampleNttStuckPost pl))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr)
    (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok :
      preDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp
          selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  rw [hinitSym]
  have _ := hsretAl; have _ := hsret344; have _ := hx8; have _ := hx1
  have h768_cap : 768 ≤ cap := by omega
  sym_stack_alloc 768
  have hsp_bound : 768 ≤ rb.sp.toNat := by omega
  have hsp_lt := rb.sp.isLt
  sym_steps to 0x34
  simp only [BitVec.sub_sub, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show rb.sp - 96#64 = (rb.sp - 768#64) + 672#64 by bv_omega]
  refine reaches_split_uninit (rb.sp - 768#64) 280 392 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit ((rb.sp - 768#64) + 280#64) 104 288 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCall
  let sp' := rb.sp - 768#64
  let sretAccPtr := sp' + 280#64
  let FrameStuck : SepProp :=
    ptsToUninit sp' 280 ∗ ptsToUninit (sretAccPtr + 104#64) 288 ∗
    ptsTo (sp' + 672#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (sp' + 688#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo (sp' + 704#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo (sp' + 720#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo (sp' + 736#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (sp' + 752#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsToUninit sretPtr 344 ∗ KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp
  let CallRest : SepProp :=
    StackBelow sp' (cap - 768) ∗ ptsToUninit sretAccPtr 104 ∗
    RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗ m.Heap physAvail slotsAvail ∗ FrameStuck
  change Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) _ _
  refine Reaches.mono_pre (by dsimp only [CallRest, FrameStuck, sretAccPtr, sp']; sep_perm)
    (step_atom_call26_enter (R := CallRest) (rb := rbCall) (atom := initializeBobSessionAtom)
      (off := 0x34) (r := { offset := 0x34, kind := .call26,
                            target := .sym pqxdhAcceptSym false, addend := 0 })
      hcode (by decide) rfl rfl rfl hnoVen34 (by decide) (by decide) ?_)
  rw [show pl.targetBase (.sym pqxdhAcceptSym false) = pl.symAddr pqxdhAcceptSym from rfl]
  let rbAcc : MachineRegs :=
    { rbCall with x30 := (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) + 4#64 }
  have hstuck := haccept_stuck rbAcc sretAccPtr (cap - 768)
    (by change sp'.toNat % 16 = 0; dsimp only [sp']; bv_omega) (by omega) rfl
    (by dsimp [rbAcc, rbCall]; exact hx0) (by dsimp [sretAccPtr, sp']; bv_omega)
    (by dsimp [sretAccPtr, sp']; bv_omega) hpre_ok hdiv (by omega) (by omega)
  refine Reaches.mono_pre (by dsimp only [rbAcc, CallRest, sp']; sep_perm)
    (Reaches.mono_post (sampleNttStuckPost_absorb_frame pl FrameStuck)
      (Reaches.frame FrameStuck hstuck))

end BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
