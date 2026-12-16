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
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoInitBobSessionDecomp

/-!
# `ratchet::initialize_bob_session` & `SampleNTT` Divergence (`LibsignalBinary.Proofs.Protocol.Pqxdh4`)

Proves `0-sorry` the terminating `AbiCallOk` contract (`initialize_bob_session_ok` /
`initialize_bob_session_sym_ok`, `rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`)
via `ProtoInitBobSessionDecomp` (VDec) and the `SampleNttStuckPost` divergence propagation theorem
(`initialize_bob_session_stuck`) for `P123` `libsignal_protocol::ratchet::initialize_bob_session`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolSessionCoreCtx ProtocolRatchetPqxdhCtx ro_alias_cst16_off480
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolInitBobSessionCtx protocolRatchetPqxdhCtx_to_initBobSession
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustBoxSliceOwn PublicKeyAt IdentityKeyAt KeyPairAt
  IdentityKeyPairAt ChainKeyAt OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  VecProtoChainOwn SessionStructureOwn SignalProtocolErrorOwn SignalProtocolErrorValOwn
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
  pqxdhBobPreDecapsOk pqxdhAcceptEval pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom PqxdhAcceptResultOwn pqxdhAcceptSpec
  leBytes128_pair_of_len32 reaches_split_uninit
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec sampleNttStuckPost_absorb_frame step_atom_call26_enter
)
open LibsignalBinary.Generated.Protocol (
  cst16_off200Atom cst16_off470Atom cst16_off470AtomId
  cst16_off480Atom cst16_off480AtomId cst16_off490Atom cst16_off490AtomId
)
open GeneratedLean.VDec.ProtoInitBobSessionDecomp (
  protoInitBobSessionMachCFG protoInitBobSessionHints protoInitBobSessionIR
  protoInitBobSession_ir_0 protoInitBobSession_ir_1 protoInitBobSession_ir_2
  protoInitBobSession_ir_4 protoInitBobSession_ir_5 protoInitBobSession_ir_6
  protoInitBobSession_decompiled protoInitBobSession_all64 protoInitBobSession_noVen
)
open VDec.IR (Val IRCallSpec CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList abiCallSpec abiCallSpecSret abiCallPostSret abiCallOk_conseq_bupd_ctx
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  calleeEntryOk_falsePre irFnOkWith_abiSret2
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Separation-Logic Helpers for `ProtoInitBobSessionDecomp` -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem hq_idem (w : BitVec 128) : word128OfBytesLE (leBytes128 w) 0 = w := by simp

private theorem split32_16 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp [AtomSep.Pure.leBytes128_length]]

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
  rw [ptsTo_append (by simp), show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp,
      ptsTo_append (by simp), show (leBytes128 (word128OfBytesLE bs 16)).length = 16 by simp]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_spqr_params (p authPtr : BitVec 64) (pqrKey pad4 : List (BitVec 8))
    (maxJump : BitVec 32) (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (haNe : authPtr ≠ 0#64) (haBnd : authPtr.toNat + 32 ≤ 2 ^ 64) (hpqr32 : pqrKey.length = 32) :
    (ptsToU64 p .full authPtr ∗
      ptsToU64 (p + 8#64) .full (BitVec.zeroExtend 64 (32#32 : BitVec 32)) ∗
      ptsToU32 (p + 16#64) .full maxJump ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE cst16_off470Atom.bytes 0)) ∗
      ptsTo (p + 36#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 1#32 := by
  have hcst470 : leBytes128 (word128OfBytesLE cst16_off470Atom.bytes 0) =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 1#32)) := by decide
  have hw32 : BitVec.zeroExtend 64 (32#32 : BitVec 32) = BitVec.ofNat 64 pqrKey.length := by
    rw [hpqr32]; rfl
  rw [hcst470, hw32,
      ptsTo_append (by simp), show (leBytes32 2000#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp,
      ptsTo_append (by simp), show (leBytes32 1#32).length = 4 by simp]
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hp, hpad4, haNe, by omega, by omega⟩, emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_rustVecU8_fixed {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n) (hn : 0 < n) (hn63 : n < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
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
    (hoik33 : ourIk.serialize.length = 33) (hoikNe : oikBuf ≠ 0#64) (hoikBnd : oikBuf.toNat + 33 ≤ 2 ^ 64)
    (htik33 : theirIk.serialize.length = 33) (htikNe : tikBuf ≠ 0#64) (htikBnd : tikBuf.toNat + 33 ≤ 2 ^ 64)
    (hrk32 : rk.length = 32) (hrkNe : rkBuf ≠ 0#64) (hrkBnd : rkBuf.toNat + 32 ≤ 2 ^ 64)
    (hek33 : theirEk.serialize.length = 33) (hekNe : ekBuf ≠ 0#64) (hekBnd : ekBuf.toNat + 33 ≤ 2 ^ 64)
    (hpqLe : pqState.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hscTail : scTail.length = 96) (hppkTail : ppkTail.length = 40) (hpkbTail : pkbTail.length = 24) :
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
    SessionStructureOwn block base .full (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) := by
  have hcst480 : leBytes128 (word128OfBytesLE cst16_off480Atom.bytes 0) = leBytes64 32#64 ++ leBytes64 0#64 := by decide
  have hcst490 : leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0) =
      leBytes32 4#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) := by decide
  have hsplit490 : ptsTo (base + 0x148#64) .full (leBytes128 (word128OfBytesLE cst16_off490Atom.bytes 0)) =
      (ptsToU32 (base + 0x148#64) .full 4#32 ∗ ptsToU32 (base + 0x14c#64) .full 0#32 ∗
        ptsToU32 (base + 0x150#64) .full 0#32 ∗ ptsToU32 (base + 0x154#64) .full 0#32) := by
    rw [hcst490, ptsTo_append (by simp), show (leBytes32 4#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp,
        ptsTo_append (by simp), show (leBytes32 0#32).length = 4 by simp]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hcst480, AtomSep.Pure.leBytes128_append, hsplit490,
      ← ptsToU64_pair_eq (base + 0x40#64), ← ptsToU64_pair_eq (base + 0x78#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hoik := pack_rustVecU8_fixed (block := block) (hdrPtr := base) (n := 33) (by omega) hoik33 (by decide) (by decide) hoikNe hoikBnd
  have htik := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x18#64) (n := 33) (by bv_omega) htik33 (by decide) (by decide) htikNe htikBnd
  have hrk := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x30#64) (n := 32) (by bv_omega) hrk32 (by decide) (by decide) hrkNe hrkBnd
  have hek := pack_rustVecU8_fixed (block := block) (hdrPtr := base + 0x60#64) (n := 33) (by bv_omega) hek33 (by decide) (by decide) hekNe hekBnd
  have hrc : (ptsToU64 (base + 0x48#64) .full 0#64 ∗ ptsToU64 (base + 0x50#64) .full 8#64 ∗
      ptsToU64 (base + 0x58#64) .full 0#64) ⊢ VecProtoChainOwn block (base + 0x48#64) .full [] := by
    dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 8#64)
    simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; sep_perm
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
  have hsc : (ptsToU64 (base + 0x90#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x98#64) .full scTail) ⊢
      OptProtoChainOwn block (base + 0x90#64) .full none :=
    Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hscTail⟩, emp_sepConj]; sep_perm)
      (sepExists_intro _ scTail)
  have hppk : (ptsToU64 (base + 0xf8#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x100#64) .full ppkTail) ⊢
      OptPendingPreKeyOwn block (base + 0xf8#64) .full none :=
    Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hppkTail⟩, emp_sepConj]; sep_perm)
      (sepExists_intro _ ppkTail)
  have hpkb : (ptsToU64 (base + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (base + 0x130#64) .full pkbTail) ⊢
      OptPendingKyberOwn block (base + 0x128#64) .full none :=
    Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨by bv_omega, hpkbTail⟩, emp_sepConj]; sep_perm)
      (sepExists_intro _ pkbTail)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hoik htik hrk hek
  dsimp only [SessionStructureOwn, protoSessionNew]
  rw [show (4#8 : BitVec 8).zeroExtend 32 = 4#32 from rfl, pure_eq_emp hbase344, emp_sepConj]
  sep_rw [hoik, htik, hrk, hrc, hek, hpq, hsc, hppk, hpkb]; sep_cancel

/-! ## 2. `CalleeEnv` and Terminating `AbiCallOk` (`initialize_bob_session_ok`) -/

private def initBobCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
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
      s = abiCallSpecSret 1 0 (spqrInitialStateB2ACallSpec spqrInitB2A m.Heap m.Block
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
      s = abiCallSpecSret 1 0 (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block
        sretAccPtr paramsPtr ctBoxPtr dqP dqCt
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
        physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed),
    fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False
  ]

private theorem csinv_maxJump (selfSess : Bool) :
    (if ConditionHolds .EQ (AtomSep.subPState (BitVec.zeroExtend 32 (if selfSess then 1#8 else 0#8)) 0#32) then
      25000#32 else ~~~0#32) = (if selfSess then 0xffffffff#32 else 25000#32) := by
  cases selfSess <;> decide

set_option hygiene false in
local macro "ir_call_pk_ser" ptr:term:max pk:term:max pa:term:max sa:term:max
    buf:ident len:ident h33:ident hne:ident hbnd:ident hlen:ident : tactic => `(tactic| (
  ir_call (publicKeySerializeSpec m $ptr dqP $pk $pa $sa) with $buf $len
  rotate_left 1; · exact ⟨$ptr, $pk, $pa, $sa, rfl⟩
  · exact ⟨rfl, by omega, by omega⟩
  dsimp only [BoxSliceRegsOwn]
  have $h33 : ($pk).serialize.length = 33 := by simp [PublicKey.serialize, ($pk).bytes.toList_length]
  ir_pure_left ⟨_, $hne, $hbnd, $hlen⟩
  rw [$h33:term] at $hbnd $hlen ⊢; simp only [show ¬(33 = 0) by decide, ↓reduceIte]; subst $len))

set_option maxHeartbeats 800000 in
/-- Terminating `AbiCallOk` contract for `P123` `libsignal_protocol::ratchet::initialize_bob_session`
(`rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`). -/
theorem initialize_bob_session_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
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
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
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
        physAvail slotsAvail physNeed slotsNeed stackNeed bobPre) := by
  unfold initializeBobSessionSym; rw [hpl.sym_50]
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hbob (by unfold ProtocolInitBobSessionCtx; sep_cancel)
  have hro470 : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded cst16_off470Atom.bytes :=
    Entails.trans hbob (Entails.trans (by unfold ProtocolInitBobSessionCtx; sep_cancel)
      (roDataAtomLoaded_noRelocs (atom := cst16_off470Atom) (by decide) (by decide)))
  have hro480 : ctx ⊢ ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes :=
    Entails.trans hsess (Entails.trans (by unfold ProtocolSessionCoreCtx; sep_cancel)
      (Entails.trans (ro_alias_cst16_off480 hpl)
        (roDataAtomLoaded_noRelocs (atom := cst16_off480Atom) (by decide) (by decide))))
  have hro490 : ctx ⊢ ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes :=
    Entails.trans hbob (Entails.trans (by unfold ProtocolInitBobSessionCtx; sep_cancel)
      (roDataAtomLoaded_noRelocs (atom := cst16_off490Atom) (by decide) (by decide)))
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr cst16_off470AtomId) .discarded cst16_off470Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off480AtomId) .discarded cst16_off480Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off490AtomId) .discarded cst16_off490Atom.bytes
  let spec := initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
    (pqxdhBobEval F kyberDecaps spqrInitB2A) sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr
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
        exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro470
          (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro480 hro490)))
      exact Entails.trans (sepConj_mono_left _ hro) Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  let subStack := stackNeed - 768
  let callees := initBobCallees F kyberDecaps spqrInitB2A m paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed
  have hnoVen : ∀ {t : AtomSep.ObjLink.TargetRef} (r : AtomSep.ObjLink.RelocSite),
      r ∈ initializeBobSessionAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) → r.target = t →
      pl.veneerAt initializeBobSessionAtom.id r.offset = none :=
    fun r hr hk ht => protoInitBobSession_noVen pl (fun off _ => hpl.no_veneers initializeBobSessionAtom.id off) r hr hk ht
  have hsub_all : acceptStackNeed ≤ subStack ∧ initBobPostAcceptSubStack m ≤ subStack := by
    have hle : acceptStackNeed.max (initBobPostAcceptSubStack m) ≤ subStack := by dsimp only [subStack]; omega
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hle, Nat.le_trans (Nat.le_max_right _ _) hle⟩
  have hsub_acc : acceptStackNeed ≤ subStack := hsub_all.1
  have hsub_post : initBobPostAcceptSubStack m ≤ subStack := hsub_all.2
  have hsub_spqr : 65536 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ subStack :=
    Nat.le_trans (Nat.le_max_left _ _) hsub_post
  have hsub_wsc : sessionStateWithSenderChainStackNeed m ≤ subStack :=
    Nat.le_trans (Nat.le_max_right _ _) hsub_post
  have hsub_malloc : m.mallocStackNeed ≤ subStack :=
    Nat.le_trans (Nat.le_add_left _ 65536) (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) 65536) hsub_spqr)
  have hsub_pkser : 32 + m.mallocStackNeed ≤ subStack := by
    have hm := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left m.mallocStackNeed m.reallocStackNeed) 65536) hsub_spqr
    omega
  have hcallees : VDec.Lift.CalleeAbiEnv onExit initializeBobSessionAtom pl ctx subStack
      protoInitBobSessionMachCFG.symSigs callees protoInitBobSessionMachCFG.sretSyms :=
    calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht) fun _ ⟨pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rdlAllocSpec]; omega,
            rt.rust_alloc_ok m pa sa hrt hm⟩
      | 1 => by
        cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht) fun _ hs =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [rustNoAllocShimSpec]; omega,
            rt.rust_no_alloc_shim_ok hrt⟩
      | 2 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨pPtr, aPtr, sretP, unauth, aKey, pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [spqrInitialStateB2ACallSpec]; omega,
            hspqr.spqr_initial_state_b2a_ok pPtr aPtr sretP .full .full unauth aKey pa sa⟩
      | 3 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨sretP, selfP, kpP, ckP, dqKp, sd, kp, ck, pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [sessionStateWithSenderChainSpec]; omega,
            session_state_with_sender_chain_sym_ok m sretP selfP kpP ckP dqKp .full sd kp ck pa sa
              sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
              (sessionStateWithSenderChainStackNeed m) hpl rt hcore hsess hdrop hrt hm (Nat.le_refl _)
              (Nat.le_refl _) (Nat.le_refl _)⟩
      | 4 => by
        cases h; exact calleeEntryOk_abi rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨pkP, pk, pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeySerializeSpec]; omega,
            public_key_serialize_sym_ok m pkP dqP pk pa sa hpl rt hcore hrt hm⟩
      | 5 => by cases h; exact calleeEntryOk_falsePre fun _ hf => False.elim hf
      | 6 => by
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk ht => hnoVen r hr hk ht)
          fun _ ⟨sretAccP, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [pqxdhAcceptSpec]; omega,
            haccept_ok sretAccP⟩
      | 7 | 8 | 10 | 11 | 12 => by cases h; exact calleeEntryOk_data
      | 9 => by cases h; exact calleeEntryOk_falsePre fun _ hf => False.elim hf
      | n + 13 => by cases h
  have hsym7 : callees.symAddr 7 = pl.atomAddr cst16_off470AtomId := by
    simp [callees, initBobCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoInitBobSessionMachCFG]
  have hsym11 : callees.symAddr 11 = pl.atomAddr cst16_off480AtomId := by
    simp [callees, initBobCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoInitBobSessionMachCFG]
  have hsym12 : callees.symAddr 12 = pl.atomAddr cst16_off490AtomId := by
    simp [callees, initBobCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoInitBobSessionMachCFG]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 initializeBobSessionAtom
    protoInitBobSessionMachCFG protoInitBobSessionHints protoInitBobSessionIR callees specC 2 0 subStack
    hcode protoInitBobSession_decompiled protoInitBobSession_all64 rfl rfl rfl
    (by dsimp [specC, spec, initializeBobSessionSpec, protoInitBobSessionHints, subStack]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abiSret2 fun ab sretA a0 a1 hab => ?_
  have hab0_bnd : (ab 0).toNat + 672 ≤ 2 ^ 64 := by
    have h := (hab.1 0 672 (by simp [protoInitBobSessionIR])).2; dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_al : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  rw [show VDec.IR.allocasUninit ab protoInitBobSessionIR.allocas 0 = ptsToUninit (ab 0) 672 ∗ emp from rfl]
  dsimp only [specC, spec, initializeBobSessionSpec, roCtx]
  ir_pure_left ⟨hsret_eq, ha0_eq, ha1_eq, hsretAl, hsret344, hterm, _, hphys, hslots⟩
  subst sretA a0 a1
  ir_alloca_split (ab 0) [280, 104, 288]
  ir_blk protoInitBobSession_ir_0
  ir_call (abiCallSpecSret 1 0 (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block (ab 0 + 280#64) paramsPtr ctBoxPtr dqP dqCt
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
    physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
  rotate_left 1; · exact ⟨ab 0 + 280#64, rfl⟩
  · exact ⟨by bv_omega, rfl, by bv_omega, by bv_omega, hterm, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1_lo, hsa1_lo⟩
  dsimp only [pqxdhBobEval]
  cases hacc : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | error err =>
    dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
    ir_exists pad4; ir_exists pad48; ir_pure_left ⟨_, hpad4, hpad48⟩
    ir_exists rv; ir_pure_left hrvMatch
    ir_steps
    ir_branch hb0; · exfalso; simp at hb0
    ir_sep_apply (reloc_speVal_and_ne_neg2 m.Block rv (ab 0 + 280#64 + 8#64) (sretPtr + 8#64) (by bv_omega))
    ir_exists errBs; ir_pure_left ⟨herrBsLen, _⟩
    ir_sep_rw [split48_16 herrBsLen]
    ir_alloca_split (ab 0) [4, 16, 16, 16, 228]
    ir_alloca_split sretPtr [8, 16, 16, 16, 288]
    ir_blk protoInitBobSession_ir_1
    simp only [hq_idem, BitVec.add_assoc]
    ir_sep_rw [(split48_16 (p := sretPtr + 8#64) herrBsLen).symm]
    ir_sep_apply (AtomSep.sepImp_mp (ptsTo (sretPtr + 8#64) .full errBs)
      (SignalProtocolErrorValOwn m.Block (sretPtr + 8#64) .full rv))
    ir_materialize_uninit (sretPtr + 56#64), tail288, htail288
    ir_alloca_reclaim (ab 0) 672 [4, 16, 16, 16, 228, 4, 4, 16, 16, 16, 48, 288]
    ir_blk protoInitBobSession_ir_6
    dsimp only [VDec.Lift.abiCallPostSret, specC, spec, initializeBobSessionSpec,
      SessionStructureResultOwn, SignalProtocolErrorOwn]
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
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsret344, htail288⟩ Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ rv))))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hrvMatch Entails.rfl))))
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
    ir_alloca_split (ab 0) [32, 32, 32, 4, 12, 32, 32, 4, 12, 32, 56]
    dsimp only [RecipientParamsOwn, IdentityKeyPairAt]
    ir_exists pad6; ir_pure_left ⟨hp304, hpad6⟩; ir_pure_left hpair64
    ir_blk protoInitBobSession_ir_2
    simp only [hq_idem, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_alloca_reclaim (ab 0 + 280#64) 104 [4, 16, 16, 16, 16, 16, 16, 4]
    ir_alloca_split (ab 0 + 280#64) [16, 4, 16, 4, 64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    rw [hsym7]
    simp only [hq_idem, BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [(split32_16 (p := ab 0 + 112#64) hrk32).symm,
               (split32_16 (p := ab 0 + 144#64) hck32).symm,
               (split32_16 (p := ab 0 + 192#64) hpqr32).symm]
    ir_alloca_reclaim (ab 0) 32 [16, 16]
    ir_materialize_uninit (ab 0 + 316#64), pad4_spqr, hpad4_spqr
    rw [csinv_maxJump selfSess, show BitVec.ofInt 64 192 = 192#64 from rfl]
    have hpack_spqr := pack_spqr_params (ab 0 + 280#64) (ab 0 + 192#64) pqrKey pad4_spqr
      (if selfSess then 0xffffffff#32 else 25000#32) (by bv_omega) hpad4_spqr (by bv_omega) (by bv_omega) hpqr32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_spqr
    ir_sep_apply hpack_spqr
    ir_call (abiCallSpecSret 1 0 (spqrInitialStateB2ACallSpec spqrInitB2A m.Heap m.Block
      (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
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
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hpq_pair]
    ir_blk protoInitBobSession_ir_4
    simp only [hq_idem]
    ir_alloca_reclaim (ab 0 + 24#64) 8 [8]
    dsimp only [IdentityKeyAt]
    have hpa2_bd : sessionStateNewPhysNeed + sessionStateWithSenderChainPhysNeed ≤ pa2 := by
      dsimp only [initBobPostAcceptPhysNeed] at hpn; omega
    have hsa2_bd : sessionStateNewSlotsNeed + sessionStateWithSenderChainSlotsNeed ≤ sa2 := by
      dsimp only [initBobPostAcceptSlotsNeed] at hsln; omega
    have hssn_p : sessionStateNewPhysNeed = 3 * mallocPhysCost 33 + mallocPhysCost 32 := rfl
    have hssn_s : sessionStateNewSlotsNeed = 3 * mallocSlotsCost 33 + mallocSlotsCost 32 := rfl
    ir_call_pk_ser paramsPtr ourIk.publicKey pa2 sa2 oikBuf oikLen hoik33 hoikNe hoikBnd hoikLen
    ir_steps
    ir_call_pk_ser (paramsPtr + 128#64) theirIk.publicKey (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)
      tikBuf tikLen htik33 htikNe htikBnd htikLen
    ir_steps; ir_call rustNoAllocShimSpec; rotate_left 1; · rfl
    ir_steps
    set pa4 := pa2 - mallocPhysCost 33 - mallocPhysCost 33
    set sa4 := sa2 - mallocSlotsCost 33 - mallocSlotsCost 33
    ir_call (rdlAllocSpec m.Heap m.Block pa4 sa4 m.mallocStackNeed) with rkBuf
    rotate_left 1; · exact ⟨pa4, sa4, rfl⟩
    · exact ⟨by decide, by decide, by decide, by decide,
        by change mallocPhysCost 32 ≤ pa4; dsimp only [pa4]; omega,
        by change mallocSlotsCost 32 ≤ sa4; dsimp only [sa4]; omega⟩
    ir_pure_left ⟨hrkNe, _, _, hrkBnd⟩
    rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hrkBnd ⊢
    ir_steps; ir_branch hoom; · exfalso; simp [hrkNe] at hoom
    dsimp only [SpqrRawParamsOwn]
    ir_exists spqrPad4; ir_pure_left ⟨_, hspqrPad4, _, _, _⟩
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_alloca_reclaim (ab 0 + 192#64) 32 [32]
    ir_alloca_reclaim (ab 0 + 280#64) 392 [8, 8, 4, 4, 4, 4, 4, 4, 64, 288]
    ir_alloca_split (ab 0 + 280#64) [16, 16, 16, 16, 16, 16, 16, 8, 16, 16, 96, 8, 40, 8, 24, 16, 48]
    ir_sep_rw [split32_16 (p := ab 0 + 112#64) hrk32]
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_blk protoInitBobSession_ir_5
    set pa5 := pa4 - mallocPhysCost 32
    set sa5 := sa4 - mallocSlotsCost 32
    ir_call_pk_ser (paramsPtr + 160#64) theirEk pa5 sa5 ekBuf ekLen hek33 hekNe hekBnd hekLen
    ir_steps; rw [hsym11, hsym12]
    have hw64_idem : ∀ w : BitVec 64, word64OfBytesLE (leBytes64 w) 0 = w := fun w => by simp
    simp only [hq_idem, hw64_idem, BitVec.add_assoc, BitVec.reduceAdd]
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
    ir_call (abiCallSpecSret 3 0 (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr (ab 0 + 280#64)
      ourRatchetKpPtr (ab 0 + 144#64) dqRkp .full
      (protoSessionNew 4#8 ourIk theirIk rk theirEk pqState) ourRatchetKp ck pa6 sa6
      sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
      (sessionStateWithSenderChainStackNeed m)))
    rotate_left 1; · exact ⟨sretPtr, ab 0 + 280#64, ourRatchetKpPtr, ab 0 + 144#64, dqRkp, _, ourRatchetKp, ck, pa6, sa6, rfl⟩
    · exact ⟨rfl, by bv_omega, rfl, by bv_omega, hsretAl, hsret344,
        by dsimp only [pa6, pa5, pa4, initBobPostAcceptPhysNeed, sessionStateNewPhysNeed] at hpn ⊢; omega,
        by dsimp only [sa6, sa5, sa4, initBobPostAcceptSlotsNeed, sessionStateNewSlotsNeed] at hsln ⊢; omega⟩
    ir_exists pa7; ir_exists sa7; ir_pure_left ⟨hpa7_lo, hsa7_lo⟩
    ir_steps
    dsimp only [ChainKeyAt]; ir_pure_left _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_alloca_reclaim (ab 0) 672 [16, 8, 8, 16, 16, 16, 16, 4, 12, 16, 16, 32, 4, 12, 32, 56, 344, 48]
    ir_blk protoInitBobSession_ir_6
    dsimp only [VDec.Lift.abiCallPostSret, specC, spec, initializeBobSessionSpec,
      SessionStructureResultOwn]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((SessionStructureOwn m.Block sretPtr .full _ ∗
        (PublicKeyAt paramsPtr dqP ourIk.publicKey ∗
         DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
         KeyPairAt (paramsPtr + 64#64) dqP ourSpkKp ∗
         PublicKeyAt (paramsPtr + 128#64) dqP theirIk.publicKey ∗
         PublicKeyAt (paramsPtr + 160#64) dqP theirEk ∗
         DefsLayout.KemKeyPairOwn m.Block (paramsPtr + 192#64) dqP kpkPub kpkSec ∗
         ptsToU64 (paramsPtr + 224#64) dqP ctBoxPtr ∗
         Pqxdh1a.OptKeyPairAt (paramsPtr + 232#64) dqP ourOpkKp ∗
         ptsToU8 (paramsPtr + 297#64) dqP (if selfSess then 1#8 else 0#8) ∗
         ptsTo (paramsPtr + 298#64) dqP pad6) ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa7 sa7) ∗ (ptsToUninit (ab 0) 672 ∗ emp))) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa7)
    refine Entails.trans ?_ (sepExists_intro _ sa7)
    refine pure_sepConj_intro_left
      ⟨by dsimp only [pa6, pa5, pa4, initBobPostAcceptPhysNeed, sessionStateNewPhysNeed] at hpa7_lo hpn ⊢; omega,
       by dsimp only [sa6, sa5, sa4, initBobPostAcceptSlotsNeed, sessionStateNewSlotsNeed] at hsa7_lo hsln ⊢; omega⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad6)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hp304, hpad6⟩ Entails.rfl)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left hpair64 Entails.rfl))))
    sep_cancel

abbrev initialize_bob_session_ok :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] F kyberDecaps spqrInitB2A m
      sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp
      physAvail slotsAvail physNeed slotsNeed stackNeed
      acceptPhysNeed acceptSlotsNeed acceptStackNeed
      hpl rt hcore hsess (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) =>
    @initialize_bob_session_of_ctx_ok onExit pl ctx _ F kyberDecaps spqrInitB2A m
      sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp
      physAvail slotsAvail physNeed slotsNeed stackNeed
      acceptPhysNeed acceptSlotsNeed acceptStackNeed
      hpl rt hcore hsess (Entails.trans hrat protocolRatchetPqxdhCtx_to_initBobSession)

/-- Alias following the `*_sym_of_ctx_ok` naming convention across `Protocol/*`. -/
abbrev initialize_bob_session_sym_of_ctx_ok := @initialize_bob_session_of_ctx_ok

/-- Alias following the `*_sym_ok` naming convention across `Protocol/*`. -/
abbrev initialize_bob_session_sym_ok := @initialize_bob_session_ok

section InitBobStuck

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (hpl : ProtocolPlacementCore pl)
include hpl

/-- Generic `stuckPost`-parametric divergence propagation for `initialize_bob_session`. -/
theorem initialize_bob_session_stuck_gen (stuckPost : BitVec 64 → SepProp)
    (habsorb : ∀ (Frame : SepProp) (pc' : BitVec 64), stuckPost pc' ∗ Frame ⊢ stuckPost pc')
    (hbob : ctx ⊢ ProtocolInitBobSessionCtx pl)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (callPhys callSlots callStack : Nat)
    (hpn : acceptPhysNeed ≤ callPhys := by omega)
    (hsln : acceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + acceptStackNeed ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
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
        pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        ¬ Kyber1024DecapsTerminates kpkSec →
        acceptPhysNeed ≤ physAvail → acceptSlotsNeed ≤ slotsAvail →
        Reaches onExit (pl.symAddr pqxdhAcceptSym)
          (ctx ∗ regsOwn rbAcc ∗ StackBelow rbAcc.sp capAcc ∗
            ptsToUninit sretAccPtr 104 ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            m.Heap physAvail slotsAvail)
          stuckPost)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      stuckPost := by
  unfold initializeBobSessionSym
  rw [hpl.sym_50]
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hbob (by unfold ProtocolInitBobSessionCtx; sep_cancel)
  have _ := hsretAl; have _ := hsret344; have _ := hx8; have _ := hx1
  have h768_cap : 768 ≤ cap := by omega
  sym_stack_alloc 768
  have hsp_bound : 768 ≤ rb.sp.toNat := by omega
  have hsp_lt := rb.sp.isLt
  sym_steps to 0x34
  simp only [BitVec.sub_sub, BitVec.add_assoc, BitVec.reduceAdd]
  have hsub96 : rb.sp - 96#64 = (rb.sp - 768#64) + 672#64 := by bv_omega
  rw [hsub96]
  refine reaches_split_uninit (rb.sp - 768#64) 280 392 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit ((rb.sp - 768#64) + 280#64) 104 288 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCall
  let sretAccPtr := (rb.sp - 768#64) + 280#64
  let FrameStuck : SepProp :=
    ptsToUninit (rb.sp - 768#64) 280 ∗
    ptsToUninit (((rb.sp - 768#64) + 280#64) + 104#64) 288 ∗
    ptsTo ((rb.sp - 768#64) + 672#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo ((rb.sp - 768#64) + 688#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo ((rb.sp - 768#64) + 704#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo ((rb.sp - 768#64) + 720#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo ((rb.sp - 768#64) + 736#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo ((rb.sp - 768#64) + 752#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsToUninit sretPtr 344 ∗
    KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp
  let CallRest : SepProp :=
    StackBelow (rb.sp - 768#64) (cap - 768) ∗
    ptsToUninit sretAccPtr 104 ∗
    RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
    m.Heap physAvail slotsAvail ∗ FrameStuck
  change Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) _ _
  refine Reaches.mono_pre (by dsimp only [CallRest, FrameStuck, sretAccPtr]; sep_perm)
    (step_atom_call26_enter (R := CallRest) (rb := rbCall)
      (atom := initializeBobSessionAtom) (off := 0x34)
      (r := { offset := 0x34, kind := .call26,
              target := .sym pqxdhAcceptSym false, addend := 0 })
      hcode (by decide) rfl rfl rfl
      (hpl.no_veneers initializeBobSessionAtom.id 0x34) (by decide) (by decide) ?_)
  have htb : pl.targetBase (.sym pqxdhAcceptSym false) = pl.symAddr pqxdhAcceptSym := rfl
  rw [htb]
  let rbAcc : MachineRegs :=
    { rbCall with x30 := (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) + 4#64 }
  have hspAcc_eq : rbAcc.sp = rb.sp - 768#64 := rfl
  have hspAcc_al : rbAcc.sp.toNat % 16 = 0 := by rw [hspAcc_eq]; bv_omega
  have hx8Acc : rbAcc.x8 = sretAccPtr := rfl
  have hx0Acc : rbAcc.x0 = paramsPtr := by dsimp [rbAcc, rbCall]; exact hx0
  have hsretAcc_al : sretAccPtr.toNat % 8 = 0 := by dsimp [sretAccPtr]; bv_omega
  have hsretAcc_104 : sretAccPtr.toNat + 104 ≤ 2 ^ 64 := by dsimp [sretAccPtr]; bv_omega
  have hstuck := haccept_stuck rbAcc sretAccPtr (cap - 768)
    hspAcc_al (by omega) hx8Acc hx0Acc hsretAcc_al hsretAcc_104
    hpre_ok hdiv (by omega) (by omega)
  refine Reaches.mono_pre ?_
    (Reaches.mono_post (habsorb FrameStuck) (Reaches.frame FrameStuck hstuck))
  dsimp only [rbAcc, CallRest]
  sep_perm

end InitBobStuck

/-- Symbol-addressed `SampleNttStuckPost` divergence propagation for `initialize_bob_session`
matching `Cli.ExtDepsProtocol.initialize_bob_session_stuck` when
`pqxdhBobPreDecapsOk ... = true` and `¬ Kyber1024DecapsTerminates kpkSec`. -/
abbrev initialize_bob_session_stuck :=
  fun {onExit} {pl} {ctx} [SepPersistent ctx] m hpl (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) =>
    @initialize_bob_session_stuck_gen onExit pl ctx _ m hpl
      (SampleNttStuckPost pl) (sampleNttStuckPost_absorb_frame pl)
      (Entails.trans hrat protocolRatchetPqxdhCtx_to_initBobSession)

end LibsignalBinary.Proofs.Protocol.Pqxdh4
