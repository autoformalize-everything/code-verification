/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoFindRecvChainIdxDecomp
import GeneratedLean.VDec.ProtoTripleApplyDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2

/-!
# Unmodified-Protocol Ratchet Helpers (`SynRatchet.RatchetProtoHelpers`)

`RatchetStateOwnProto` / `TripleRatchetOwnProto` generalize `RatchetStateOwn` to arbitrary
`rcChs : List ProtoChainData` (allowing non-empty `senderRatchetKeyPrivate` under `Bug03`) and
verify `consume_message_key_zero_jump_proto_ok` and `tr_apply_to_session_state_proto_ok` directly
against the unmodified `Protocol` atoms.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.Pure (
  leBytes128_length leBytes128_append leBytes128_word128OfBytesLE
  leBytes64_length leBytes64_word64OfBytesLE leBytes32_length
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.RustStd
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (chainHmac messageKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet MessageType
)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCst8Ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DropGlue
open LibsignalBinary.Proofs.Protocol.CoreCurve
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenValOwn keyToBytes32_bytesToKey32_of_len32
)
open LibsignalBinary.Proofs.Protocol.SessionClone0
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed leBytes128_pair_of_len32 dealloc_no_refund_in_runtime_ctx
  slt_one_eq_true_iff
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2
open LibsignalBinary.Proofs.Protocol.TripleRatchet1
open LibsignalBinary.Generated.Protocol (
  cst16_off1a0Atom cst16_off1b0Atom cst8_off38Atom cst16_off3b0Atom cst16_off3b0AtomId
)
open GeneratedLean.VDec.ProtoFindRecvChainIdxDecomp
open GeneratedLean.VDec.ProtoTripleApplyDecomp
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallPost abiCallSpec abiCallSpecSret abiCallOk_conseq_bupd_ctx
  irFnOkWith_abi2 irFnOkWith_abi3 calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-! ## 1. Generalized `RatchetState` / `TripleRatchet` Spatial Layouts -/

/-- `176`-byte `RatchetState` whose `receiver_chains` holds arbitrary `ProtoChainData` entries
(allowing non-empty `senderRatchetKeyPrivate` under `Synthetic/Bug03`). -/
@[expose] def RatchetStateOwnProto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (rs : RatchetState) (rcChs : List ProtoChainData) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 176 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    VecProtoChainOwn block ptr dq rcChs ∗
    OptSenderChainAt (ptr + 0x18#64) dq rs.senderChain ∗
    ptsTo (ptr + 0x80#64) dq (keyToBytes32 rs.rootKey) ∗
    ptsToU64 (ptr + 0xa0#64) dq (BitVec.ofNat 64 rs.maxForwardJumps) ∗
    ptsToU32 (ptr + 0xa8#64) dq rs.previousCounter ∗
    ptsTo (ptr + 0xac#64) dq pad

/-- `264`-byte `TripleRatchet` carrying `RatchetStateOwnProto` with arbitrary `rcChs`. -/
@[expose] def TripleRatchetOwnProto (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData) : SepProp :=
  ⌜ptr.toNat + 264 ≤ 2 ^ 64⌝ ∗
  RatchetStateOwnProto block ptr dq tr.ratchet rcChs ∗
  RustVecU8Own block (ptr + 0xb0#64) dq tr.pqrState ∗
  IdentityKeyAt (ptr + 0xc8#64) dq tr.localIdentityKey ∗
  IdentityKeyAt (ptr + 0xe8#64) dq tr.remoteIdentityKey

/-- `rcChs` matches `rcs` on `senderRatchetKey` bytes (regardless of `senderRatchetKeyPrivate`). -/
@[expose] def RecvChainsMatchKeys (rcs : List ReceiverChain) (rcChs : List ProtoChainData) : Prop :=
  List.Forall₂ (fun rc ch => ch.senderRatchetKey = rc.senderRatchetKey.serialize) rcs rcChs

/-! ## 2. Shared Spatial & IR Micro-Helpers -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

local macro "bv_add" : tactic => `(tactic| simp only [BitVec.add_assoc, BitVec.reduceAdd])
local macro "bv_add_at" "(" hs:ident,+ ")" : tactic => `(tactic| simp only [BitVec.add_assoc, BitVec.reduceAdd] at $hs*)

local macro "next_simd" h:ident "," hs:ident : tactic => `(tactic|
  have $h := simdCsEq_after_call ‹CalleeSavedPreserved _ _› $hs)

private abbrev ptsPair := LibsignalBinary.Proofs.Protocol.SessionClone0.ptsToU64_pair_eq

private theorem q_idem (w : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 w) 0) = leBytes128 w := by
  rw [leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact ptsTo_uninit_of_full p bs

private theorem ptsTo_le128_u64_pair (p lo hi : BitVec 64) :
    ptsTo p .full (leBytes128 (hi ++ lo)) = (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) := by
  rw [leBytes128_append, ← ptsPair p]

local macro "cal_ok" f:ident "," hpl:term "," atom:term ","
    pat:term "," hs:ident "," sp:ident "," body:term : tactic => `(tactic|
  (exact $f rfl (fun r _ _ _ => ($hpl).no_veneers ($atom).id r.offset)
    fun _ $pat => ⟨_, $hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by unfold $sp; dsimp only; omega, $body⟩))

private theorem ptsToUninit_merge2 {p q : BitVec 64} {m n : Nat} (hq : q = p + BitVec.ofNat 64 m)
    (hb : m + n ≤ 2 ^ 64) : (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p (m + n) := by
  subst hq; exact Entails.of_eq (ptsToUninit_add hb).symm

private theorem ptsToUninit_split3 {p : BitVec 64} {a b c : Nat} (h : a + b + c ≤ 2 ^ 64) :
    ptsToUninit p (a + b + c) =
      (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b)) c) := by
  rw [ptsToUninit_add h, ptsToUninit_add (by omega), sepConj_assoc]

private theorem ptsToUninit_split4 {p : BitVec 64} {a b c d : Nat} (h : a + b + c + d ≤ 2 ^ 64) :
    ptsToUninit p (a + b + c + d) =
      (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b)) c ∗
        ptsToUninit (p + BitVec.ofNat 64 (a + b + c)) d) := by
  rw [ptsToUninit_add h, ptsToUninit_split3 (by omega)]; simp only [sepConj_assoc]

private theorem loadPairQ_32 {p : BitVec 64} {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 h32]
  rw [ptsTo_append (by simp), leBytes128_length]

private theorem orr1_eq_add1 {p : BitVec 64} (hal : p.toNat % 8 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hlt := p.isLt
  have hadd : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  ext i hi; rw [BitVec.getElem_or]
  simp only [BitVec.getElem_eq_testBit_toNat, hadd, show (1#64 : BitVec 64).toNat = 1 from rfl]
  cases i with
  | zero => simp [show p.toNat % 2 = 0 by omega, show (p.toNat + 1) % 2 = 1 by omega]
  | succ j => simp [Nat.testBit_succ, show (p.toNat + 1) / 2 = p.toNat / 2 by omega]

private theorem rustVec_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (v : List (BitVec 8)) :
    RustVecU8Own block p .full v ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.length) ∗
        (if cap = 0 then emp else ptsTo buf .full v ∗
          ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap) := by
  unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl

private theorem pack_rustVecU8 {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : v.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      (if cap = 0 then emp else ptsTo buf .full v ∗
        ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block buf cap)) ⊢
      RustVecU8Own block hdrPtr .full v := by
  have h := pack_rustVecU8Src (block := block) (ptr := hdrPtr) (bufPtr := buf) (dq := .full)
    (cap := cap) (bs := v) ⟨hhdr, hle, h63, hne, hbnd⟩
  simpa only [↓reduceIte] using h

private theorem pack_vecChain {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {cap : Nat} {chs : List ProtoChainData}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : chs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (h104 : 104 * cap < 2 ^ 63) (hne : buf ≠ 0#64) (hal : buf.toNat % 8 = 0)
    (hbnd : buf.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      (if cap = 0 then emp else ProtoChainSliceOwn block buf .full chs ∗
        ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
        block buf (104 * cap))) ⊢ VecProtoChainOwn block hdrPtr .full chs := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, h104, hne, hal, hbnd⟩ ?_
  simp only [↓reduceIte]; sep_cancel

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr buf : BitVec 64} {v : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h63 : v.length < 2 ^ 63) (hnz : v.length ≠ 0)
    (hne : buf ≠ 0#64) (hbnd : buf.toNat + v.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 v.length) ∗ ptsToU64 (hdrPtr + 8#64) .full buf ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      ptsTo buf .full v ∗ block buf v.length) ⊢
      RustVecU8Own block hdrPtr .full v := by
  refine Entails.trans ?_ (pack_rustVecU8 hhdr (Nat.le_refl _) h63 hne hbnd)
  simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

/-! ## 3. `find_receiver_chain_index` Over Arbitrary `rcChs` (`dqRs = .full`) -/

private def findReceiverChainIndexProtoSpec (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 rcChs.length ∧ rb.x2 = theirEkPtr ∧
      RecvChainsMatchKeys rcs rcChs ∧
      104 * rcChs.length < 2 ^ 63 ∧
      (rcChs.length = 0 ∨ bufPtr.toNat + 104 * rcChs.length ≤ 2 ^ 64)⌝ ∗
    ProtoChainSliceOwn block bufPtr .full rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ rb' =>
    ⌜FindIdxRetRegs rb' (rcs.findIdx? (fun c => c.senderRatchetKey == theirEk))⌝ ∗
    ProtoChainSliceOwn block bufPtr .full rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk

#derive_abi_frames findReceiverChainIndexProtoSpec

private def findIdxCallees (pl : LinkPlacement) (dqEk : Dfrac)
    (theirEkPtr : BitVec 64) (theirEk : PublicKey) : CalleeEnv :=
  calleeEnvOfList pl protoFindRecvChainIdxMachCFG.symSigs [
    fun s => ∃ sretPtr slicePtr bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr .full bs),
    fun _ => False,
    fun s => ∃ ptrA pkA, s = abiCallSpec 2 1 (publicKeyEqSpec ptrA theirEkPtr .full dqEk pkA theirEk)
  ]

private theorem pack_protoChain_open {block : BitVec 64 → Nat → SepProp}
    {p pkBuf : BitVec 64} {pkCap : Nat} {hdC : ProtoChainData}
    (h104 : p.toNat + 104 ≤ 2 ^ 64) (h24 : p.toNat + 24 ≤ 2 ^ 64)
    (hle : hdC.senderRatchetKey.length ≤ pkCap) (h63 : pkCap < 2 ^ 63)
    (hnz : pkCap ≠ 0) (hne : pkBuf ≠ 0#64) (hbnd : pkBuf.toNat + pkCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (p + 8#64) .full pkBuf ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 hdC.senderRatchetKey.length) ∗
      ptsTo pkBuf .full hdC.senderRatchetKey ∗
      ptsToUninit (pkBuf + BitVec.ofNat 64 hdC.senderRatchetKey.length)
        (pkCap - hdC.senderRatchetKey.length) ∗ block pkBuf pkCap ∗
      RustVecU8Own block (p + 24#64) .full hdC.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn block (p + 48#64) .full hdC.messageKeys ∗
      OptProtoChainKeyOwn block (p + 72#64) .full hdC.chainKey) ⊢
    ProtoChainOwn block p .full hdC := by
  have hv := pack_rustVecU8 h24 hle h63 hne hbnd (block := block)
  simp only [hnz, ↓reduceIte] at hv
  unfold ProtoChainOwn; refine pure_sepConj_intro_left h104 ?_; sep_rw [hv]; sep_cancel

private theorem find_receiver_chain_index_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rcs : List ReceiverChain) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexProtoSpec block bufPtr theirEkPtr dqEk rcs rcChs theirEk) := by
  intro rb cap hsp hcap
  have h38 : ctx ⊢ ProtocolFindRecvChainCst8Ctx pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  refine Reaches.mono_pre (sepConj_mono_left _ (Entails.trans
    (Entails.of_eq (pers_dup ctx)) (sepConj_mono Entails.rfl h38))) ?_
  dsimp only [ProtocolFindRecvChainCst8Ctx]
  sym_open_inv as ⟨cst8Bytes, hcst8_len⟩
  set ctx' := ctx ∗ ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded cst8Bytes
  have hctx_l : ctx' ⊢ ctx := sepConj_elim_left _ _
  have hcore' := Entails.trans hctx_l hcore
  have hcode : ctx' ⊢ CodeAtomLoaded findRecvChainIdxAtom pl :=
    Entails.trans hctx_l (Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel))
  have hro1b0 : ctx' ⊢ RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom pl :=
    Entails.trans hctx_l (Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel))
  have hro' := Entails.trans hctx_l hro; have hlog' := Entails.trans hctx_l hlog
  have hbb' := AbiCallOk.mono_ctx hctx_l hbb
  suffices hcall : AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx'
      (findReceiverChainIndexProtoSpec block bufPtr theirEkPtr dqEk rcs rcChs theirEk) from
    Reaches.mono_pre (by dsimp only [ctx']; sep_perm) (hcall rb cap hsp hcap)
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off1a0Atom.id) .discarded LibsignalBinary.Generated.Protocol.cst16_off1a0Atom.bytes ∗
    ptsTo (pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off1b0Atom.id) .discarded LibsignalBinary.Generated.Protocol.cst16_off1b0Atom.bytes ∗
    ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded cst8Bytes
  have hro_ctx : ctx' ⊢ roCtx :=
    Entails.trans (Entails.of_eq (pers_dup ctx'))
      (sepConj_mono
        (Entails.trans hro' (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel)
          (Entails.trans (ro_alias_cst16_off1a0 hpl) (roDataAtomLoaded_noRelocs rfl (by decide)))))
        (Entails.trans (Entails.of_eq (pers_dup ctx'))
          (sepConj_mono (Entails.trans hro1b0 (roDataAtomLoaded_noRelocs rfl (by decide)))
            (sepConj_elim_right _ _))))
  let spec := findReceiverChainIndexProtoSpec block bufPtr theirEkPtr dqEk rcs rcChs theirEk
  let specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => roCtx ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  have hcallees : CalleeAbiEnv onExit findRecvChainIdxAtom pl ctx' 80
      protoFindRecvChainIdxMachCFG.symSigs (findIdxCallees pl dqEk theirEkPtr theirEk)
      protoFindRecvChainIdxMachCFG.sretSyms := by
    refine calleeAbiEnv_ofList fun i _ h => ?_
    match i with
    | 0 => cases h; cal_ok calleeEntryOk_abi_sret, hpl, findRecvChainIdxAtom, ⟨sp, sl, bs, hs⟩, hs,
        publicKeyDeserializeSpec, public_key_deserialize_sym_ok sp sl .full bs hpl hcore' hlog' hlog_align hlog_bnd
    | 1 => cases h; exact calleeEntryOk_data
    | 2 => cases h; cal_ok calleeEntryOk_abi, hpl, findRecvChainIdxAtom, ⟨pA, pkA, hs⟩, hs,
        publicKeyEqSpec, public_key_eq_sym_ok pA theirEkPtr .full dqEk pkA theirEk hpl hcore' hbb'
    | _ + 3 => simp at h
  have hsym3 : (findIdxCallees pl dqEk theirEkPtr theirEk).symAddr 3 = pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off1a0Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, LibsignalBinary.Generated.Protocol.cst16_off1a0Atom]
  have hsym4 : (findIdxCallees pl dqEk theirEkPtr theirEk).symAddr 4 = pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off1b0Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, LibsignalBinary.Generated.Protocol.cst16_off1b0Atom]
  have hsym5 : (findIdxCallees pl dqEk theirEkPtr theirEk).symAddr 5 = pl.atomAddr cst8_off38Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, cst8_off38Atom]
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hro_ctx) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    findRecvChainIdxAtom protoFindRecvChainIdxMachCFG protoFindRecvChainIdxHints protoFindRecvChainIdxIR
    (findIdxCallees pl dqEk theirEkPtr theirEk) specC 3 2 80 hcode
    protoFindRecvChainIdx_decompiled protoFindRecvChainIdx_all64
    rfl rfl rfl rfl ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abi3 fun ab a0 a1 a2 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoFindRecvChainIdxIR.allocas 0 =
    ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp from rfl]
  have hab0_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64 := Nat.le_trans (hab.1 0 192 rfl).2 (by decide)
  have hab0_al : (ab 0).toNat % 16 = 0 := hab.2 0 0 rfl
  conv => enter [7]; dsimp only [specC, spec, findReceiverChainIndexProtoSpec, roCtx]
  ir_pure_left ⟨hx0, hx1, hx2, hmatchAll, h104, hbufOr⟩; subst a0 a1 a2
  ir_blk protoFindRecvChainIdx_ir_0; ir_undef u0
  let tail := abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 rcChs.length), .i64 theirEkPtr] 2
  let goal := fun rv => tail rv ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp
  have hret_post : ∀ (tag idxV : BitVec 64) (res : Option Nat),
      (match res with | some i => tag = 1#64 ∧ idxV = BitVec.ofNat 64 i | none => tag = 0#64) →
      res = rcs.findIdx? (fun c => c.senderRatchetKey == theirEk) →
      IRReaches protoFindRecvChainIdxIR (findIdxCallees pl dqEk theirEkPtr theirEk) ab goal 8 [.i64 tag, .i64 idxV]
        (ProtoChainSliceOwn block bufPtr .full rcChs ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ roCtx)
        (tailPost := tail) := by
    intro tag idxV res htag hres
    ir_blk protoFindRecvChainIdx_ir_8
    dsimp only [goal, tail, abiCallPost, specC, spec, findReceiverChainIndexProtoSpec, FindIdxRetRegs]
    rw [← hres]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((ProtoChainSliceOwn block bufPtr .full rcChs ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗
        (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp)))
      (sepConj_mono_left _ (Entails.trans (pure_sepConj_intro_left (by cases res <;> simpa using htag) Entails.rfl) (bupd_intro _)))
  cases hmatchAll with
  | nil =>
    simp only [List.length_nil]
    ir_branch hz; swap; · exfalso; revert hz; decide
    ir_blk protoFindRecvChainIdx_ir_7
    exact IRReaches.conseq (by dsimp only [roCtx]; sep_cancel) (hret_post 0#64 _ none rfl rfl)
  | @cons rc ch rest rcsRest hhd_key htl_match =>
    have hlen_ne0 : BitVec.ofNat 64 (ch :: rcsRest).length ≠ 0#64 := by
      simp only [List.length_cons] at h104 ⊢; bv_omega
    ir_branch hz; · exfalso; exact hlen_ne0 (by simpa [beq_iff_eq] using hz)
    have hab0_sp1 : ptsToUninit (ab 0) 192 =
        (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 160) :=
      ptsToUninit_split3 (a := 16) (b := 16) (c := 160) (by decide)
    ir_sep_rw [hab0_sp1]; ir_blk protoFindRecvChainIdx_ir_1
    have hf_ab32 : (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE LibsignalBinary.Generated.Protocol.cst16_off1b0Atom.bytes 0)) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE LibsignalBinary.Generated.Protocol.cst16_off1a0Atom.bytes 0)) ∗
        ptsToUninit (ab 0 + 32#64) 160) ⊢ |==> ptsToUninit (ab 0) 192 := by
      sep_rw [ptsTo_to_uninit (p := ab 0) (bs := leBytes128 (word128OfBytesLE LibsignalBinary.Generated.Protocol.cst16_off1b0Atom.bytes 0))
                (n := 16) (leBytes128_length _),
              ptsTo_to_uninit (p := ab 0 + 16#64) (bs := leBytes128 (word128OfBytesLE LibsignalBinary.Generated.Protocol.cst16_off1a0Atom.bytes 0))
                (n := 16) (leBytes128_length _)]
      refine Entails.trans ?_ (bupd_intro _); rw [hab0_sp1]; sep_cancel
    ir_sep_apply hf_ab32
    have horr : ((ab 0 + BitVec.ofInt 64 40) ||| 1#64) = ab 0 + 41#64 := by
      change ((ab 0 + 40#64) ||| 1#64) = ab 0 + 41#64
      rw [orr1_eq_add1 (by bv_omega)]; bv_omega
    rw [horr, show BitVec.zeroExtend 64 104#32 = 104#64 from rfl,
        show BitVec.zeroExtend 64 1#32 = 1#64 from rfl,
        show BitVec.ofNat 64 (ch :: rcsRest).length * 104#64 = BitVec.ofNat 64 (104 * (ch :: rcsRest).length) from
          mul_104_bv (n := (ch :: rcsRest).length) (by omega)]
    have hcurBnd : bufPtr.toNat + 104 * (ch :: rcsRest).length ≤ 2 ^ 64 := hbufOr.resolve_left (by simp)
    have hab0_sp2 : ptsToUninit (ab 0) 192 =
        (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 40 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit (ab 0 + 112#64) 80) :=
      ptsToUninit_split4 (a := 40) (b := 40) (c := 32) (d := 80) (by decide)
    have hloop : ∀ (remR : List ReceiverChain) (remC : List ProtoChainData)
        (hm : RecvChainsMatchKeys remR remC) (idx : Nat) (curPtr : BitVec 64)
        (v6 v7 v8 : BitVec 64) (d8 : BitVec 128) (Frame : SepProp),
        remC ≠ [] → 104 * (idx + remC.length) < 2 ^ 63 →
        curPtr.toNat + 104 * remC.length ≤ 2 ^ 64 →
        findIdxFrom (fun c => c.senderRatchetKey == theirEk) idx remR =
          (rc :: rest).findIdx? (fun c => c.senderRatchetKey == theirEk) →
        (ProtoChainSliceOwn block curPtr .full remC ∗ Frame ⊢
          ProtoChainSliceOwn block bufPtr .full (ch :: rcsRest)) →
        IRReaches protoFindRecvChainIdxIR (findIdxCallees pl dqEk theirEkPtr theirEk) ab goal 4
          [.i64 (curPtr + 16#64), .i64 (ab 0 + 41#64), .i64 theirEkPtr, .i64 1#64,
           .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 (104 * remC.length)),
           .i64 v6, .i64 v7, .i64 v8, .v128 d8]
          (ProtoChainSliceOwn block curPtr .full remC ∗ Frame ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ roCtx)
          (tailPost := tail) := by
      intro remR remC hm
      induction hm with
      | nil => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
      | @cons hdR hdC tlR tlC hkey htl ih =>
        intro idx curPtr v6 v7 v8 d8 Frame _ h104_r hcur_r hfind_eq hframe
        simp only [ProtoChainSliceOwn]; dsimp only [ProtoChainOwn]; ir_pure_left hcur104
        ir_open_inv (rustVec_open block curPtr hdC.senderRatchetKey)
          as [pkCap, pkBuf, hcur24, hpkLe, hpk63, hpkNz, hpkBnd]
        have hser33 : hdC.senderRatchetKey.length = 33 := by
          rw [hkey]; rcases hdR.senderRatchetKey with ⟨⟨bs, hbs⟩⟩; simp [PublicKey.serialize, hbs]
        have hpkCap_nz : pkCap ≠ 0 := by omega
        simp only [hpkCap_nz, ↓reduceIte]
        have hpack_hd := pack_protoChain_open (block := block) (hdC := hdC)
          hcur104 hcur24 hpkLe hpk63 hpkCap_nz hpkNz hpkBnd
        ir_sep_rw [hab0_sp2]; ir_blk protoFindRecvChainIdx_ir_4
        rw [show (curPtr + 16#64) + 0xfffffffffffffff8#64 = curPtr + 8#64 by bv_omega]
        ir_call (publicKeyDeserializeSpec (ab 0 + 40#64) pkBuf .full hdC.senderRatchetKey)
        swap; · exact ⟨rfl, rfl, rfl, by omega, by bv_omega, by omega⟩
        rw [hkey, publicKey_deserialize_serialize]; rw [hkey] at hpack_hd
        dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_pure_left ⟨_, hpad7⟩; ir_steps
        ir_branch hne1; swap; · exfalso; revert hne1; decide
        have hunf_pk : PublicKeyAt (ab 0 + 41#64) .full hdR.senderRatchetKey =
            (⌜(ab 0 + 41#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 41#64) .full hdR.senderRatchetKey.bytes.toList) := rfl
        rw [show (ab 0 + 40#64) + 1#64 = ab 0 + 41#64 by bv_omega]; ir_sep_rw [hunf_pk]; ir_pure_left _
        let pkBs := hdR.senderRatchetKey.bytes.toList
        have hpkLen : pkBs.length = 32 := hdR.senderRatchetKey.bytes.toList_length
        have hpk_sp := loadPairQ_32 (p := ab 0 + 41#64) hpkLen
        rw [show (ab 0 + 41#64) + 16#64 = ab 0 + 57#64 by bv_omega] at hpk_sp
        ir_sep_rw [hpk_sp]; refine IRReaches.step rfl ?_
        dsimp only [VDec.IR.wpBlock, protoFindRecvChainIdx_ir_2]
        refine VDec.IR.wpOps_step ⟨.full,
          leBytes128 (word128OfBytesLE pkBs 0), leBytes128 (word128OfBytesLE pkBs 16), _,
          by simp, by simp,
          by change _ ⊢ ptsTo (ab 0 + 41#64) .full _ ∗ ptsTo ((ab 0 + 41#64) + 16#64) .full _ ∗ _
             bv_add; sep_perm, ?_⟩
        ir_steps
        conv => enter [5]; dsimp only [VDec.IR.envGet, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, VDec.IR.Val.as64]
        simp only [q_idem, show (ab 0 + 41#64) + 16#64 = ab 0 + 57#64 by bv_omega]
        ir_sep_rw [(loadPairQ_32 (p := ab 0 + 80#64) hpkLen).symm]
        have hpack_pk80 : ptsTo (ab 0 + 80#64) .full pkBs ⊢ PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey :=
          pure_sepConj_intro_left (by bv_omega) Entails.rfl
        ir_sep_apply hpack_pk80
        ir_call (publicKeyEqSpec (ab 0 + 80#64) theirEkPtr .full dqEk hdR.senderRatchetKey theirEk) with eqRet
        swap; · exact ⟨rfl, rfl⟩
        ir_pure_left heqRet; subst eqRet; ir_steps
        have hf_ab192 : (ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 0#8 ∗
            ptsTo (ab 0 + 41#64) .full (leBytes128 (word128OfBytesLE pkBs 0)) ∗
            ptsTo (ab 0 + 57#64) .full (leBytes128 (word128OfBytesLE pkBs 16)) ∗
            ptsTo (ab 0 + (40#64 + 33#64)) .full pad7 ∗ PublicKeyAt (ab 0 + 80#64) .full hdR.senderRatchetKey ∗
            ptsToUninit (ab 0 + 112#64) 80) ⊢ |==> ptsToUninit (ab 0) 192 := by
          have h2 : (ptsTo (ab 0 + 41#64) .full (leBytes128 (word128OfBytesLE pkBs 0)) ∗
              ptsTo (ab 0 + 57#64) .full (leBytes128 (word128OfBytesLE pkBs 16))) ⊢
              |==> ptsToUninit (ab 0 + 41#64) 32 := by
            rw [← hpk_sp]; exact ptsTo_to_uninit hpkLen
          have h3 : ptsTo (ab 0 + (40#64 + 33#64)) .full pad7 ⊢ |==> ptsToUninit (ab 0 + 73#64) 7 := by
            rw [show ab 0 + (40#64 + 33#64) = ab 0 + 73#64 by bv_omega]; exact ptsTo_to_uninit hpad7
          unfold PublicKeyAt
          sep_rw [ptsTo_to_uninit (p := ab 0 + 40#64) (bs := [0#8]) (n := 1) rfl, h2, h3,
            (pure_sepConj_elim_left fun _ => ptsTo_to_uninit hpkLen :
              (⌜(ab 0 + 80#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 80#64) .full pkBs) ⊢
                |==> ptsToUninit (ab 0 + 80#64) 32)]
          refine Entails.trans ?_ (bupd_intro _)
          rw [hab0_sp2, ptsToUninit_split3 (p := ab 0 + 40#64) (a := 1) (b := 32) (c := 7) (by decide)]
          simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        have hjoin : (ProtoChainOwn block curPtr .full hdC ∗
            ProtoChainSliceOwn block (curPtr + 104#64) .full tlC ∗ Frame) ⊢
            ProtoChainSliceOwn block bufPtr .full (ch :: rcsRest) :=
          Entails.trans (by simp only [ProtoChainSliceOwn]; sep_cancel) hframe
        cases hmatch : (hdR.senderRatchetKey == theirEk) with
        | true =>
          simp only [↓reduceIte]; ir_branch hbit; swap; · exfalso; revert hbit; decide
          ir_sep_apply hf_ab192; ir_sep_apply hpack_hd
          exact IRReaches.conseq (by sep_rw [hjoin]; sep_cancel)
            (hret_post 1#64 (BitVec.ofNat 64 idx) (some idx) ⟨rfl, rfl⟩
              (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; ir_branch hbit; · exfalso; revert hbit; decide
          ir_sep_apply hf_ab192; ir_sep_apply hpack_hd; ir_blk protoFindRecvChainIdx_ir_3
          cases htl with
          | nil =>
            simp only [List.length_cons, List.length_nil]
            ir_branch heq0; swap; · exfalso; revert heq0; decide
            ir_blk protoFindRecvChainIdx_ir_7
            exact IRReaches.conseq (by sep_rw [hjoin]; sep_cancel)
              (hret_post 0#64 _ none rfl (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
          | @cons hdR2 hdC2 tlR2 tlC2 hkey2 htl2 =>
            ir_branch heq0
            · exfalso
              have hne104 : BitVec.ofNat 64 (104 * (hdC :: hdC2 :: tlC2).length) ≠ 104#64 := by
                intro h0; have ht := congrArg BitVec.toNat h0
                have hlt : 104 * (hdC :: hdC2 :: tlC2).length < 2 ^ 64 := by simp at h104_r ⊢; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (104#64 : BitVec 64).toNat = 104 from rfl] at ht
                simp at ht
              exact hne104 (by simpa [AtomSep.subPState] using heq0)
            have hsub104 : BitVec.ofNat 64 (104 * (hdC :: hdC2 :: tlC2).length) - 104#64 =
                BitVec.ofNat 64 (104 * (hdC2 :: tlC2).length) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            rw [hsub104, show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) by bv_omega,
                show (curPtr + 16#64) + 104#64 = (curPtr + 104#64) + 16#64 by bv_omega]
            exact IRReaches.conseq (by sep_cancel)
              (ih (idx + 1) (curPtr + 104#64) _ _ _ _ (ProtoChainOwn block curPtr .full hdC ∗ Frame)
                (by simp) (by simp at h104_r ⊢; omega) (by simp at hcur_r ⊢; bv_omega)
                (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]) (Entails.trans (by sep_perm) hjoin))
    refine IRReaches.conseq ?_
      (hloop (rc :: rest) (ch :: rcsRest) (.cons hhd_key htl_match) 0 bufPtr _ _ _ _ emp
        (by simp) (by simpa using h104) hcurBnd (findIdxFrom_zero _ _) (by sep_cancel))
    dsimp only [roCtx]; sep_cancel

/-! ## 4. Zero-Jump `RatchetState::consume_message_key` Over Arbitrary `rcChs` -/

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexProtoSpec_frameX16 findReceiverChainIndexProtoSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

private theorem req_32_le_max : 32 ≤ MAX_MALLOC_REQ := by decide

/-- Zero-jump (`counter = ck.index`, `ck.index ≠ 0xffffffff`, `findReceiverChainIndex = some ci`)
spec for `RatchetState::consume_message_key` preserving `senderRatchetKeyPrivate` on all chains. -/
@[expose] def consumeMkZeroJumpProtoSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr : List (BitVec 8))
    (ci : Nat) (ch0 : ProtoChainData)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = ck.index ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      rs.maxForwardJumps < 2 ^ 64 ∧
      ck.index ≠ BitVec.allOnes 32 ∧
      RecvChainsMatchKeys rs.receiverChains rcChs ∧
      rs.findReceiverChainIndex theirEk = some ci ∧
      rcChs[ci]? = some ch0 ∧
      2 * mallocPhysCost 32 ≤ physAvail ∧ 2 * mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwnProto block rsPtr .full rs rcChs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr .full ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ConsumeMessageKeyResultOwn block sretPtr .full (.ok (.seed (ck.messageKeys F))) ∗
    RatchetStateOwnProto block rsPtr .full rs
      (rcChs.set ci { ch0 with chainKey := some (.ofChainKey (step1 F ck)) }) ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ptsToUninit ckPtr 36 ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap (physAvail - 2 * mallocPhysCost 32) (slotsAvail - 2 * mallocSlotsCost 32)

#derive_abi_frames consumeMkZeroJumpProtoSpec

private theorem vecProtoChain_payload_split_proto (block : BitVec 64 → Nat → SepProp)
    (rcBuf : BitVec 64) (rcCap : Nat) (rcChs : List ProtoChainData)
    (hrcLe : rcChs.length ≤ rcCap) :
    (if rcCap = 0 then emp
      else ProtoChainSliceOwn block rcBuf .full rcChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs.length)) (104 * (rcCap - rcChs.length)) ∗
        block rcBuf (104 * rcCap)) =
    (ProtoChainSliceOwn block rcBuf .full rcChs ∗
      if rcCap = 0 then emp
      else ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs.length)) (104 * (rcCap - rcChs.length)) ∗
        block rcBuf (104 * rcCap)) := by
  by_cases hc0 : rcCap = 0
  · subst hc0; have hnil : rcChs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [ProtoChainSliceOwn]
  · simp [hc0]

private structure ConsumeEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  m : MallocngIface onExit pl
  F : ShaCompress
  rb0 : MachineRegs
  sretPtr : BitVec 64
  ckPtr : BitVec 64
  ck : ChainKey
  pa : Nat
  sa : Nat
  stackRem : Nat
  hpl : ProtocolPlacementCore pl
  hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hhmac : ∀ paH saH outPtr keyPtr dataPtr dqKey dqData key data,
    AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
      (hmacSha256Spec F (m.Heap paH saH) outPtr keyPtr dataPtr dqKey dqData key data)
  hsp_bound : 480 ≤ rb0.sp.toNat
  hsp_al : (rb0.sp - 480#64).toNat % 16 = 0
  hst_hmac : 5120 ≤ stackRem
  hst_alloc : m.mallocStackNeed ≤ stackRem
  hpa2 : 2 * mallocPhysCost 32 ≤ pa
  hsa2 : 2 * mallocSlotsCost 32 ≤ sa
  hsret_al : sretPtr.toNat % 8 = 0
  hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64
  hckBnd : ckPtr.toNat + 36 ≤ 2 ^ 64

local macro "sym_forget" "(" p:term "," n:term "," hl:term ")" : tactic => `(tactic|
  refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) $hl ?_)

local macro "sym_alloc_32" "(" m:term "," hpl:term "," hrt:term "," hm:term ","
    pa:term "," sa:term "," hp:term "," hs:term ","
    hsIn:ident "," hsOut:ident "," outBuf:ident "," hNe:ident "," hBd:ident ")" : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := $pa) (sa := $sa) (n := 32) (by decide) req_32_le_max $hp $hs
  sym_call (rust_alloc_in_runtime_ctx $m $pa $sa ($hpl).runtime $hrt $hm)
  have $hsOut := simdCsEq_after_call ‹CalleeSavedPreserved _ _› $hsIn
  sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom
    simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  let $outBuf := (‹MachineRegs›).x0
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
  refine reaches_strip_alloc_pure (o := $outBuf) (n := 32)
    (by sep_frame; exact Entails.rfl) fun $hNe _ $hBd => ?_))

private theorem hmac1_side {spF ckPtr : BitVec 64} {key : List (BitVec 8)} {b : BitVec 8}
    (hf : spF.toNat + 384 ≤ 2 ^ 64) (hck : ckPtr.toNat + 36 ≤ 2 ^ 64) (h32 : key.length = 32) :
    (spF + 256#64).toNat + 32 ≤ 2 ^ 64 ∧ ckPtr.toNat + key.length ≤ 2 ^ 64 ∧
    key.length < 2 ^ 60 ∧ (spF + 160#64).toNat + ([b] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
    ([b] : List (BitVec 8)).length < 2 ^ 59 :=
  ⟨by bv_omega, by omega, by omega, by simp; bv_omega, by simp⟩

private abbrev ConsumeStackRest (spF sretPtr : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit spF 88 ∗ ptsToU64 (spF + 88#64) .full sretPtr ∗
  ptsToUninit (spF + 96#64) 64 ∗ ptsToUninit (spF + 192#64) 64 ∗
  ptsToUninit (spF + 256#64) 32 ∗ ptsToUninit (spF + 288#64) 96 ∗ ConsumeSavedRegs spF rb0

private abbrev ConsumePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ConsumeEnv onExit pl ctx)
    (rsPost ekOwn R : SepProp) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = E.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved E.rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow E.rb0.sp (480 + E.stackRem) ∗
    (ConsumeMessageKeyResultOwn E.m.Block E.sretPtr .full (.ok (.seed (E.ck.messageKeys E.F))) ∗
      rsPost ∗ ekOwn ∗ ptsToUninit E.ckPtr 36 ∗
      E.m.Heap (E.pa - 2 * mallocPhysCost 32) (E.sa - 2 * mallocSlotsCost 32) ∗ R)

private theorem pack_rs_proto {block : BitVec 64 → Nat → SepProp} {rsPtr : BitVec 64}
    {rs : RatchetState} {rcChs : List ProtoChainData} {pad : List (BitVec 8)}
    (h176 : rsPtr.toNat + 176 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (VecProtoChainOwn block rsPtr .full rcChs ∗ OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
      ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (rsPtr + 0xac#64) .full pad) ⊢
    RatchetStateOwnProto block rsPtr .full rs rcChs := by
  unfold RatchetStateOwnProto
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨h176, hpad⟩ Entails.rfl

private theorem pack_sret_seed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (sretPtr retBuf : BitVec 64) (ck : ChainKey)
    (pad4 tail52 : List (BitVec 8))
    (hal : sretPtr.toNat % 8 = 0) (hbnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hseed : (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length = 32)
    (hne : retBuf ≠ 0#64) (hrb : retBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 32#64 ++ leBytes64 retBuf) ∗
      ptsToU64 (sretPtr + 24#64) .full 32#64 ∗ ptsToU32 (sretPtr + 32#64) .full ck.index ∗
      ptsTo (sretPtr + 36#64) .full tail52 ∗
      ptsTo retBuf .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗ m.Block retBuf 32) ⊢
    ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ck.messageKeys F))) := by
  have hv := pack_vec32_full m (sretPtr + 8#64) retBuf
    (hmacWith F (keyToBytes32 ck.key) [0x01#8]) (by bv_omega) hseed hne hrb
  bv_add_at(hv)
  dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn, ChainKey.messageKeys, chainHmac, messageKeySeed]
  refine Entails.trans ?_ (sepExists_intro _ pad4); refine Entails.trans ?_ (sepExists_intro _ tail52)
  rw [pure_eq_emp ⟨hal, hbnd, hp4, ht52⟩, emp_sepConj]; sep_rw [hv]; sep_frame

private theorem pack_optCk_step1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (elemPtr newCkBuf : BitVec 64) (ck : ChainKey)
    (padCk : List (BitVec 8)) (h104 : elemPtr.toNat + 104 ≤ 2 ^ 64) (hpad : padCk.length = 4)
    (hbs : (hmacWith F (keyToBytes32 ck.key) [0x02#8]).length = 32)
    (hne : newCkBuf ≠ 0#64) (hbnd : newCkBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo (elemPtr + 72#64) .full (leBytes64 32#64 ++ leBytes64 newCkBuf) ∗
      ptsToU64 (elemPtr + 88#64) .full 32#64 ∗
      ptsToU32 (elemPtr + 96#64) .full (step1 F ck).index ∗ ptsTo (elemPtr + 100#64) .full padCk ∗
      ptsTo newCkBuf .full (hmacWith F (keyToBytes32 ck.key) [0x02#8]) ∗ m.Block newCkBuf 32) ⊢
    OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey (step1 F ck))) := by
  have hk : keyToBytes32 (step1 F ck).key = hmacWith F (keyToBytes32 ck.key) [0x02#8] :=
    keyToBytes32_bytesToKey32_of_len32 hbs
  have hv := pack_vec32_full m (elemPtr + 72#64) newCkBuf (keyToBytes32 (step1 F ck).key)
    (by bv_omega) (by simp [keyToBytes32]) hne hbnd
  rw [hk] at hv; bv_add_at(hv)
  dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey]
  refine Entails.trans ?_ (sepExists_intro _ padCk)
  rw [pure_eq_emp ⟨by bv_omega, hpad⟩, emp_sepConj, hk]
  bv_add; sep_rw [hv]; sep_frame

private theorem consume_post_5d4_proto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ConsumeEnv onExit pl ctx)
    (r5d4 : MachineRegs) (rsOwn ekOwn R : SepProp)
    (hsp : r5d4.sp = E.rb0.sp - 480#64) (hfp : r5d4.x29 = (E.rb0.sp - 480#64) + 384#64)
    (hx0 : r5d4.x0 = (E.rb0.sp - 480#64) + 256#64) (hx1 : r5d4.x1 = E.ckPtr)
    (hx2 : r5d4.x2 = BitVec.ofNat 64 (keyToBytes32 E.ck.key).length)
    (hx3 : r5d4.x3 = (E.rb0.sp - 480#64) + 160#64) (hx4 : r5d4.x4 = 1#64)
    (hx19 : r5d4.x19 = 1#64) (hx21 : r5d4.x21 = E.ckPtr)
    (hx27 : r5d4.x27 = (E.rb0.sp - 480#64) + 256#64) (hsimd : SimdCsEq E.rb0 r5d4) :
    let spF := E.rb0.sp - 480#64
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x5d4#64)
      (ctx ∗ regsOwn r5d4 ∗ StackBelow spF E.stackRem ∗ ptsToUninit E.sretPtr 0x58 ∗
        ConsumeStackRest spF E.sretPtr E.rb0 ∗
        ptsTo (spF + 160#64) .full [0x01#8] ∗ ptsToUninit (spF + 161#64) 31 ∗
        rsOwn ∗ ekOwn ∗ ptsTo E.ckPtr .full (keyToBytes32 E.ck.key) ∗
        ptsToU32 (E.ckPtr + 32#64) .full E.ck.index ∗
        E.m.Heap (E.pa - mallocPhysCost 32) (E.sa - mallocSlotsCost 32) ∗ R)
      (ConsumePost E rsOwn ekOwn R) := by
  rcases E with ⟨m, F, rb0, sretPtr, ckPtr, ck, pa, sa, stackRem, hpl, hcode, hrt, hm, hhmac,
    hsp_bound, hsp_al, hstack_hmac, hstack_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
  intro spF
  have hsp_lt := rb0.sp.isLt
  have hf_bnd : spF.toNat + 384 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  obtain ⟨hh2_p1, hh2_p2, hh2_p3, hh2_p4, hh2_p5⟩ := hmac1_side (b := 0x01#8) hf_bnd hckBnd hkey32
  have hven5d4 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5d4
  have hven5dc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5dc
  have hven5e8 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x5e8
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hr5d4 : r5d4 = { r5d4 with
      sp := spF, x29 := spF + 384#64, x0 := spF + 256#64, x1 := ckPtr,
      x2 := BitVec.ofNat 64 (keyToBytes32 ck.key).length,
      x3 := spF + 160#64, x4 := 1#64, x19 := 1#64, x21 := ckPtr, x27 := spF + 256#64 } := by
    cases r5d4; dsimp only at *; rw [hsp, hfp, hx0, hx1, hx2, hx3, hx4, hx19, hx21, hx27]
  rw [hr5d4]; dsimp only [ConsumeStackRest, ConsumePost]
  sym_call (hhmac (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)
    (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full (keyToBytes32 ck.key) [0x01#8])
  next_simd hs6, hsimd
  sym_steps to 0x5dc; sym_call hshim
  next_simd hs7, hs6
  sym_steps to 0x5e8
  sym_alloc_32(m, hpl, hrt, hm, (pa - mallocPhysCost 32), (sa - mallocSlotsCost 32),
    (by rw [Nat.two_mul] at hpa2; omega), (by rw [Nat.two_mul] at hsa2; omega),
    hs7, hs8, retSeedBuf, hretNe, hretBnd)
  have hseed32 := hmacWith_length F (keyToBytes32 ck.key) [0x01#8]
  rw [ptsToUninit_split3 (p := sretPtr) (a := 4) (b := 4) (c := 80) (by decide),
      ptsToUninit_split4 (p := sretPtr + 8#64) (a := 16) (b := 8) (c := 4) (d := 52) (by decide)]
  bv_add
  refine reaches_mat_uninit (sretPtr + 4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  refine reaches_mat_uninit (sretPtr + 36#64) 52 (by sep_frame; exact Entails.rfl) fun tail52 htail52 => ?_
  sym_steps to 0x7b0
  rw [leBytes128_pair_of_len32 hseed32,
      Nat.sub_sub pa, ← Nat.two_mul (mallocPhysCost 32),
      Nat.sub_sub sa, ← Nat.two_mul (mallocSlotsCost 32),
      show BitVec.truncate 32 1#64 = 1#32 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
  sym_forget(ckPtr, 32, hkey32)
  sym_forget(ckPtr + 32#64, 4, (by simp))
  refine reaches_merge_uninit ckPtr 32 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_forget(spF + 88#64, 8, (by simp))
  sym_forget(spF + 160#64, 1, (by simp))
  sym_forget(spF + 256#64, 32, hseed32)
  sep_rw [Entails.of_eq (merge_post_stack_384 spF),
    pack_sret_seed m F sretPtr retSeedBuf ck pad4 tail52 hsret_al hsret_bnd hpad4 htail52 hseed32 hretNe hretBnd]
  sym_bind_regs rbE
  exact Reaches.mono_pre (by sep_frame)
    (consume_epilogue_7b0 rb0 rbE stackRem
      (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed (ck.messageKeys F))) ∗
        rsOwn ∗ ekOwn ∗ ptsToUninit ckPtr 36 ∗
        m.Heap (pa - 2 * mallocPhysCost 32) (sa - 2 * mallocSlotsCost 32) ∗ R)
      hcode hsp_bound hsp_al rfl (simdCsEq_v8_15 hs8))

private theorem consume_mid_50c_proto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ConsumeEnv onExit pl ctx)
    (r50c : MachineRegs) (rsPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ci : Nat) (ch0 : ProtoChainData) (R : SepProp)
    (hfindIdx : ∀ bufPtr, AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexProtoSpec E.m.Block bufPtr theirEkPtr dqEk rs.receiverChains rcChs theirEk))
    (hst_free : E.m.freeStackNeed ≤ E.stackRem) (hst_find : 384 ≤ E.stackRem)
    (hne_all : E.ck.index ≠ BitVec.allOnes 32)
    (hmatchKeys : RecvChainsMatchKeys rs.receiverChains rcChs)
    (hci_opt : rs.findReceiverChainIndex theirEk = some ci) (hch0 : rcChs[ci]? = some ch0)
    (hsp : r50c.sp = E.rb0.sp - 480#64) (hfp : r50c.x29 = (E.rb0.sp - 480#64) + 384#64)
    (hx21 : r50c.x21 = E.ckPtr) (hx23 : r50c.x23 = rsPtr) (hx26 : r50c.x26 = theirEkPtr)
    (hx27 : r50c.x27 = (E.rb0.sp - 480#64) + 256#64)
    (hw28 : r50c.x28.truncate 32 = E.ck.index) (hsimd : SimdCsEq E.rb0 r50c) :
    let spF := E.rb0.sp - 480#64
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
      (ctx ∗ regsOwn r50c ∗ StackBelow spF E.stackRem ∗ ptsToUninit E.sretPtr 0x58 ∗
        ConsumeStackRest spF E.sretPtr E.rb0 ∗ ptsToUninit (spF + 160#64) 32 ∗
        RatchetStateOwnProto E.m.Block rsPtr .full rs rcChs ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗
        ptsTo E.ckPtr .full (keyToBytes32 E.ck.key) ∗
        ptsToU32 (E.ckPtr + 32#64) .full E.ck.index ∗ E.m.Heap E.pa E.sa ∗ R)
      (ConsumePost E
        (RatchetStateOwnProto E.m.Block rsPtr .full rs
          (rcChs.set ci { ch0 with chainKey := some (.ofChainKey (step1 E.F E.ck)) }))
        (PublicKeyAt theirEkPtr dqEk theirEk) R) := by
  rcases E with ⟨m, F, rb0, sretPtr, ckPtr, ck, physAvail, slotsAvail, stackRem, hpl, hcode, hrt, hm, hhmac,
    hsp_bound, hsp_al, hst_hmac, hst_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
  intro spF
  dsimp only [ConsumeStackRest, ConsumePost]
  have hsp_lt := rb0.sp.isLt
  have hf_bnd : spF.toNat + 384 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfp_sub : (spF + 384#64) - 128#64 = spF + 256#64 := by bv_omega
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hven528 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x528
  have hven54c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x54c
  have hven55c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x55c
  have hven568 := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x568
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hsp160 : ptsToUninit (spF + 160#64) 32 =
      (ptsToUninit (spF + 160#64) 1 ∗ ptsToUninit (spF + 161#64) 31) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := spF + 160#64) (m := 1) (n := 31) (by decide)
  sep_rw [Entails.of_eq hsp160]
  have hr50c : r50c = { r50c with
      sp := spF, x29 := spF + 384#64, x21 := ckPtr, x23 := rsPtr,
      x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases r50c; dsimp only at *; rw [hsp, hfp, hx21, hx23, hx26, hx27]
  rw [hr50c]; sym_steps to 0x528
  rw [hfp_sub,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 0x02#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
        BitVec.ofNat 64 (keyToBytes32 ck.key).length by rw [hkey32]; rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  obtain ⟨hh1_p1, hh1_p2, hh1_p3, hh1_p4, hh1_p5⟩ := hmac1_side (b := 0x02#8) hf_bnd hckBnd hkey32
  sym_call (hhmac physAvail slotsAvail (spF + 256#64) ckPtr (spF + 160#64) Dfrac.full Dfrac.full
    (keyToBytes32 ck.key) [0x02#8])
  next_simd hs1, hsimd
  sym_forget(spF + 160#64, 1, (by simp))
  sep_rw [Entails.of_eq hsp160.symm]
  sym_steps to 0x530; sym_branch hovf
  · exfalso; rw [hw28] at hovf; simp only [beq_iff_eq] at hovf
    exact hne_all (by change ck.index = 0xffffffff#32; bv_omega)
  conv => enter [3]; conv in RatchetStateOwnProto _ _ _ _ _ => unfold RatchetStateOwnProto VecProtoChainOwn
  sym_open_inv as ⟨padRs2, rcCap, rcBuf, hrs176_2, hpadRs2, hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩
  simp only [↓reduceIte]
  sep_rw [Entails.of_eq (vecProtoChain_payload_split_proto m.Block rcBuf rcCap rcChs hrcLe),
    Entails.of_eq (ptsPair (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rcChs.length))]
  have hbs2_32 : (hmacWith F (keyToBytes32 ck.key) [0x02#8]).length = 32 :=
    hmacWith_length F (keyToBytes32 ck.key) [0x02#8]
  sym_steps to 0x54c; rw [leBytes128_pair_of_len32 hbs2_32]
  have hf_p1 : 104 * rcChs.length < 2 ^ 63 := by omega
  have hf_p2 : rcChs.length = 0 ∨ rcBuf.toNat + 104 * rcChs.length ≤ 2 ^ 64 := by
    by_cases h0 : rcCap = 0 <;> [left; right] <;> omega
  sym_call (hfindIdx rcBuf)
  next_simd hs2, hs1
  sym_open_inv as ⟨hret_find⟩
  have hfind_eq : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
      rs.findReceiverChainIndex theirEk := rfl
  rw [hfind_eq, hci_opt] at hret_find; obtain ⟨hx0_1, hx1_ci⟩ := hret_find
  have hci_lt : ci < rcChs.length := by
    have := findIdx_lt_length hci_opt; have := hmatchKeys.length_eq; omega
  have hrcCap_ne0 : ¬ rcCap = 0 := by omega
  simp only [hrcCap_ne0, ↓reduceIte]
  sym_steps to 0x554; sym_branch hne1; · exfalso; rw [hx0_1] at hne1; simp at hne1
  sym_steps to 0x55c; sym_call hshim
  next_simd hs3, hs2
  sym_steps to 0x568
  sym_alloc_32(m, hpl, hrt, hm, physAvail, slotsAvail, (by rw [Nat.two_mul] at hpa2; omega),
    (by rw [Nat.two_mul] at hsa2; omega), hs3, hs4, newCkBuf, hnewCkNe, hnewCkBnd)
  sym_steps to 0x580; sym_branch hhs_ci
  · exfalso; rw [hx1_ci] at hhs_ci
    have hlen_lt : rcChs.length < 2 ^ 63 := by omega
    simp only [decide_eq_true_eq] at hhs_ci; bv_omega
  rw [leBytes128_pair_of_len32 hbs2_32]
  sep_rw [Entails.of_eq (protoChainSliceOwn_split m.Block Dfrac.full rcChs rcBuf ci ch0 hch0)]
  dsimp only [ProtoChainOwn]; sym_open_inv as ⟨helem104⟩
  set elemPtr := rcBuf + BitVec.ofNat 64 (104 * ci)
  change elemPtr.toNat + 104 ≤ 2 ^ 64 at helem104
  have helemAl : elemPtr.toNat % 8 = 0 := by
    have hci104 : 104 * ci < 2 ^ 63 := by omega
    clear * - hrcAl hci104; dsimp only [elemPtr]; bv_omega
  sym_steps to 0x590; sym_bind_regs r590
  have hx19_590 : r590.x19 = elemPtr := by
    dsimp only [r590, elemPtr]; rw [hx1_ci]; congr 1
    exact mul_104_bv (n := ci) (by omega)
  have hw20_590 : r590.x20.truncate 32 = (step1 F ck).index := by
    dsimp only [r590, step1]; rw [hw28]; simp
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (drop_old_opt_ck_590 m rb0 r590 spF elemPtr ch0.chainKey
      (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) stackRem
      hpl hcode hrt hm hsp_al hst_free helemAl helem104
      rfl rfl hx19_590 (simdCsEq_v8_15 hs4)) ?_
  sym_open_inv as ⟨r5a8, h5_sp, h5_fp, h5_19, h5_20, h5_21, h5_22, h5_27, hs5⟩
  have hw20_5 : r5a8.x20.truncate 32 = (step1 F ck).index := by rw [h5_20]; exact hw20_590
  sym_forget(spF + 160#64, 32, hbs2_32)
  sym_forget(spF + 256#64, 32, hbs2_32)
  sep_rw [Entails.of_eq hsp160]
  rw [ptsToUninit_split4 (p := elemPtr + 72#64) (a := 16) (b := 8) (c := 4) (d := 4) (by decide)]
  bv_add
  refine reaches_mat_uninit (elemPtr + 100#64) 4 (by sep_frame; exact Entails.rfl) fun padCk hpadCk => ?_
  have hr5 : r5a8 = { r5a8 with
      sp := spF, x29 := spF + 384#64, x19 := elemPtr,
      x21 := ckPtr, x22 := newCkBuf, x27 := spF + 256#64 } := by
    cases r5a8; dsimp only at *; rw [h5_sp, h5_fp, h5_19, h5_21, h5_22, h5_27]
  rw [hr5]; sym_steps to 0x5d4
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl, hw20_5]
  sep_rw [pack_optCk_step1 m F elemPtr newCkBuf ck padCk helem104 hpadCk hbs2_32 hnewCkNe hnewCkBnd]
  set chUpd : ProtoChainData := { ch0 with chainKey := some (.ofChainKey (step1 F ck)) }
  have hpack_elem : (RustVecU8Own m.Block elemPtr .full ch0.senderRatchetKey ∗
      RustVecU8Own m.Block (elemPtr + 24#64) .full ch0.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full ch0.messageKeys ∗
      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey (step1 F ck)))) ⊢
      ProtoChainOwn m.Block elemPtr .full chUpd :=
    pure_sepConj_intro_left helem104 Entails.rfl
  have hpack_vc := pack_vecChain (block := m.Block) (hdrPtr := rsPtr) (buf := rcBuf)
    (cap := rcCap) (chs := rcChs.set ci chUpd) hrs24 (by rw [List.length_set]; exact hrcLe)
    hrc63 hrc104_63 hrcNz hrcAl hrcBnd
  rw [List.length_set] at hpack_vc; simp only [hrcCap_ne0, ↓reduceIte] at hpack_vc
  sep_rw [hpack_elem,
    Entails.of_eq (protoChainSliceOwn_set m.Block Dfrac.full rcChs rcBuf ci chUpd hci_lt),
    Entails.of_eq (ptsPair (rsPtr + 8#64) rcBuf (BitVec.ofNat 64 rcChs.length)).symm,
    hpack_vc, pack_rs_proto (block := m.Block) (rs := rs) hrs176_2 hpadRs2]
  rw [hfp_sub,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 0x01#8 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  sym_bind_regs r5d4
  have hpost := consume_post_5d4_proto
    ⟨m, F, rb0, sretPtr, ckPtr, ck, physAvail, slotsAvail, stackRem, hpl, hcode, hrt, hm, hhmac,
      hsp_bound, hsp_al, hst_hmac, hst_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
    r5d4 (RatchetStateOwnProto m.Block rsPtr .full rs (rcChs.set ci chUpd))
    (PublicKeyAt theirEkPtr dqEk theirEk) R
    rfl rfl rfl rfl (by dsimp only [r5d4]; rw [hkey32]) rfl rfl rfl rfl rfl hs5
  exact Reaches.mono_pre (by dsimp only [ConsumeStackRest, ptsToU64]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm)) hpost)

private theorem pack_saved_regs (spF : BitVec 64) (rb0 : MachineRegs) :
    (ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (spF + 0x1b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (spF + 0x1c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x1d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    ConsumeSavedRegs spF rb0 := Entails.rfl

/-- Zero-jump (`counter = ck.index`) contract for `RatchetState::consume_message_key` preserving
arbitrary `senderRatchetKeyPrivate` on all receiver chains. -/
theorem consume_message_key_zero_jump_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqAddr : Dfrac)
    (rs : RatchetState) (rcChs : List ProtoChainData) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr : List (BitVec 8))
    (ci : Nat) (ch0 : ProtoChainData)
    (physAvail slotsAvail stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsha : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hstack : 480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail stackNeed) := by
  dsimp only [ratchetConsumeMessageKeySym]; rw [hpl.sym_05]
  let stackRem := max 5120 (max m.mallocStackNeed m.freeStackNeed)
  refine AbiCallOk.conseq
    (spec := consumeMkZeroJumpProtoSpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 physAvail slotsAvail (480 + stackRem))
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hhmac := fun paH saH outPtr keyPtr dataPtr dqK dqD key data =>
    hmac_sha256_atom_ok F (m.Heap paH saH) outPtr keyPtr dataPtr dqK dqD key data
      hcrypto hpl.no_veneers (hsha paH saH) hmemcpy hmemset
  have hfindIdx := fun bufPtr =>
    find_receiver_chain_index_proto_ok m.Block bufPtr theirEkPtr dqEk rs.receiverChains rcChs
      theirEk hpl hcore hfind hro hlog hbb hlog_align hlog_bnd
  have hst_hmac : 5120 ≤ stackRem := Nat.le_max_left _ _
  have hst_alloc : m.mallocStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hst_free : m.freeStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hst_find : 384 ≤ stackRem := by omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_al
  dsimp only [consumeMkZeroJumpProtoSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
    hsret_al, hsret_bnd, _haddr63, _haddrBnd, hmaxJumps, hne_all, hmatchKeys, hci_opt, hch0,
    hpa2, hsa2⟩ => ?_
  have hr0 : rb0 = { rb0 with
      x8 := sretPtr, x0 := rsPtr, x1 := theirEkPtr, x2 := ckPtr,
      x5 := addrStrPtr, x6 := BitVec.ofNat 64 addrStr.length } := by
    cases rb0; dsimp only at *; rw [hx8, hx0, hx1, hx2, hx5, hx6]
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  sym_open_inv as ⟨hckBnd⟩
  sym_stack_alloc 480
  have hsp_bound : 480 ≤ rb0.sp.toNat := ‹480 ≤ rb0.sp.toNat›
  have hsp_lt := rb0.sp.isLt; simp only [Nat.add_sub_cancel_left]
  conv in regsOwn rb0 => rw [hr0]
  sym_steps to 0x004
  set spF := rb0.sp - 480#64
  have hsp_tn : spF.toNat = rb0.sp.toNat - 480 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 480 ≤ 2 ^ 64 := by omega
  have hsp_al : spF.toNat % 16 = 0 := by omega
  sep_rw [Entails.of_eq (split_entry_frame_480 spF)]
  sym_steps to 0x048; rw [hw3]
  sep_rw [pack_saved_regs spF rb0]
  sym_branch hhs_ctr; swap
  · exfalso; simp only [decide_eq_false_iff_not] at hhs_ctr; exact hhs_ctr (by bv_omega)
  conv => enter [3]; conv in RatchetStateOwnProto _ _ _ _ _ => unfold RatchetStateOwnProto
  sym_open_inv as ⟨padRs, hrs176, hpadRs⟩
  sym_steps to 0x18c
  sep_rw [pack_rs_proto (block := m.Block) (rs := rs) hrs176 hpadRs]
  sym_branch hhs_jmp; swap
  · exfalso; simp only [decide_eq_false_iff_not, BitVec.le_def, ofNat64_toNat hmaxJumps] at hhs_jmp
    exact hhs_jmp (by simp)
  sym_forget(spF + 128#64, 16, (by simp))
  sym_forget(spF + 148#64, 4, (by simp))
  sym_forget(spF + 152#64, 8, (by simp))
  sep_rw [Entails.of_eq (split_288_stack spF)]
  sym_bind_regs r288
  have hw20_288 : r288.x20.truncate 32 = ck.index := by dsimp only [r288]; simp
  have hw28_288 : r288.x28.truncate 32 = ck.index := by dsimp only [r288]; simp
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reach_344_from_288 rb0 r288 spF ckPtr hcode hlog rfl rfl rfl (simdCsEq_refl rb0)) ?_
  sym_open_inv as ⟨r344, h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, h3_27, h3_20, h3_28, hs344⟩
  have hx27_3 : r344.x27 = spF + 256#64 := by rw [h3_27]; dsimp only [r288]; bv_omega
  have hw20_3 : r344.x20.truncate 32 = ck.index := by rw [h3_20]; exact hw20_288
  have hw28_3 : r344.x28.truncate 32 = ck.index := by rw [h3_28]; exact hw28_288
  have hr3 : r344 = { r344 with
      sp := spF, x29 := spF + 384#64, x21 := ckPtr,
      x22 := sretPtr, x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
    cases r344; dsimp only at *; rw [h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, hx27_3]
  rw [hr3]; sym_steps to 0x34c
  sym_branch hhs_eq; swap; · exfalso; rw [hw28_3, hw20_3] at hhs_eq; simp at hhs_eq
  sym_forget(spF + 124#64, 4, (by simp))
  sep_rw [Entails.of_eq (merge_96_to_160 spF)]
  sym_bind_regs r50c
  have hmid := consume_mid_50c_proto
    ⟨m, F, rb0, sretPtr, ckPtr, ck, physAvail, slotsAvail, stackRem, hpl, hcode, hrt, hm, hhmac,
      hsp_bound, hsp_al, hst_hmac, hst_alloc, hpa2, hsa2, hsret_al, hsret_bnd, hckBnd⟩
    r50c rsPtr theirEkPtr dqEk rs rcChs theirEk ci ch0 (ptsTo addrStrPtr dqAddr addrStr)
    hfindIdx hst_free hst_find hne_all hmatchKeys hci_opt hch0
    rfl rfl rfl rfl rfl rfl hw28_3 (simdCsEq_v8_15 hs344)
  exact Reaches.mono_pre (by dsimp only [ConsumeStackRest, ptsToU64]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => by sep_perm)) hmid)

/-! ## 5. `TripleRatchet::apply_to_session_state` Over Arbitrary `rcChs` -/

/-- `TripleRatchet::apply_to_session_state` spec for `tr.ratchet.senderChain = some sc` and
arbitrary `rcChs : List ProtoChainData`, moving `rcChs` untouched into `sd.receiverChains`. -/
@[expose] def trApplyToSessionStateProtoSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = trPtr ∧ rb.x1 = statePtr ∧
      tr.ratchet.senderChain = some sc ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    TripleRatchetOwnProto block trPtr .full tr rcChs ∗
    SessionStructureOwn block statePtr .full sd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗
      SessionStructureOwn block statePtr .full { applyTrProto tr sd with receiverChains := rcChs } ∗
      heap pa sa

#derive_abi_frames trApplyToSessionStateProtoSpec

section ApplyProto

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn IdentityKeyAt

private def TrSessionFrame (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block statePtr .full sd.localIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId

private abbrev TrApplyCore (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) : SepProp :=
  ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
  ptsToUninit ab0 128 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
  RustVecU8Own block (trPtr + 0xb0#64) .full tr.pqrState ∗
  ptsToUninit (trPtr + 0xc8#64) 64 ∗ TrSessionFrame block statePtr sd ∗
  RustVecU8Own block (statePtr + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
  ptsToU32 (statePtr + 0x14c#64) .full tr.ratchet.previousCounter

private abbrev TrMidFrameProto (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ab0 trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) : SepProp :=
  TrApplyCore pl block ab0 trPtr statePtr tr sd ∗
  VecProtoChainOwn block trPtr .full rcChs ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState

private def ScWords (statePtr w21 w22 w23 w24 w25 : BitVec 64) (w28 : BitVec 32)
    (ckPad : List (BitVec 8)) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w21 ∗ ptsToU64 (statePtr + 0x98#64) .full w22 ∗
  ptsToU64 (statePtr + 0xa0#64) .full w21 ∗ ptsToU64 (statePtr + 0xa8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xb0#64) .full w24 ∗ ptsToU64 (statePtr + 0xb8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
  ptsToU64 (statePtr + 0xd0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗
  ptsToU64 (statePtr + 0xe0#64) .full w25 ∗ ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗
  ptsToU32 (statePtr + 0xf0#64) .full w28 ∗ ptsTo (statePtr + 0xf4#64) .full ckPad

private theorem ofNat64_ne_zero {n : Nat} (h64 : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro hz; exact hne ((ofNat64_eq_zero_iff h64).mp hz)

private theorem vecBuf_clear (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptr .full v ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
      |==> ptsToUninit ptr cap := by
  have hu := ptsToUninit_add (addr := ptr) (m := v.length) (n := cap - v.length) (by omega)
  rw [show v.length + (cap - v.length) = cap by omega] at hu
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq hu.symm)))

private theorem ptsToU64_to_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ptsTo_to_uninit (leBytes64_length v)

private theorem forget_hdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  unfold ptsToU64
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
    rw [List.append_assoc, ptsTo_append (by simp), leBytes64_length,
        ptsTo_append (by simp), leBytes64_length]
    bv_add
  rw [hcat]; exact ptsTo_to_uninit (by simp)

private theorem forget_ck32 (p w0 w1 w2 : BitVec 64) (w3 : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ |==> ptsToUninit p 32 := by
  unfold ptsToU64 ptsToU32
  have hcat : (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes32 w3) ∗
      ptsTo (p + 28#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes32 w3 ++ pad)))) := by
    repeat rw [ptsTo_append (by simp [hpad])]
    simp only [leBytes64_length, leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hcat]; exact ptsTo_to_uninit (by simp [hpad])

private theorem pack_some_sc {block : BitVec 64 → Nat → SepProp}
    {statePtr pubBuf privBuf ckBuf : BitVec 64} {sc : SenderChain} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4)
    (hpubNe : pubBuf ≠ 0#64) (hpubBd : pubBuf.toNat + 33 ≤ 2 ^ 64)
    (hprivNe : privBuf ≠ 0#64) (hprivBd : privBuf.toNat + 32 ≤ 2 ^ 64)
    (hckNe : ckBuf ≠ 0#64) (hckBd : ckBuf.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo pubBuf .full sc.ratchetKey.publicKey.serialize ∗ block pubBuf 33 ∗
      ptsTo privBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ block privBuf 32 ∗
      ptsTo ckBuf .full (keyToBytes32 sc.chainKey.key) ∗ block ckBuf 32 ∗
      ScWords statePtr 33#64 pubBuf 32#64 privBuf ckBuf sc.chainKey.index ckPad) ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full (some (.ofSenderChain sc)) := by
  have hpubLen : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  have hprivLen := sc.ratchetKey.privateKey.bytes.toList_length
  have hckLen : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hp1 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0x90#64) (buf := pubBuf)
    (v := sc.ratchetKey.publicKey.serialize) (by bv_omega) (by omega) (by omega) hpubNe (by omega)
  have hp2 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xa8#64) (buf := privBuf)
    (v := sc.ratchetKey.privateKey.bytes.toList) (by bv_omega) (by omega) (by omega) hprivNe (by omega)
  have hp3 := pack_rustVecU8_exact (block := block) (hdrPtr := statePtr + 0xd8#64) (buf := ckBuf)
    (v := keyToBytes32 sc.chainKey.key) (by bv_omega) (by omega) (by omega) hckNe (by omega)
  have hmk : (ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗ ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
      ptsToU64 (statePtr + 0xd0#64) .full 0#64) ⊢ VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full [] := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
    simp only [↓reduceIte, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  unfold OptProtoChainOwn ProtoChainOwn OptProtoChainKeyOwn ScWords
  dsimp only [ProtoChainData.ofSenderChain, ProtoChainKeyData.ofChainKey]
  rw [hpubLen] at hp1; rw [hprivLen] at hp2; rw [hckLen] at hp3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hmk ⊢
  refine pure_sepConj_intro_left (by bv_omega) ?_; sep_rw [hp1, hp2, hmk, hp3]
  have hck : (RustVecU8Own block (statePtr + 0xd8#64) .full (keyToBytes32 sc.chainKey.key) ∗
      ptsToU32 (statePtr + 0xf0#64) .full sc.chainKey.index ∗ ptsTo (statePtr + 0xf4#64) .full ckPad) ⊢
      ∃ₛ pad, ⌜(statePtr + 0xd8#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block (statePtr + 0xd8#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (statePtr + 0xf0#64) .full sc.chainKey.index ∗ ptsTo (statePtr + 0xf4#64) .full pad := by
    refine Entails.trans ?_ (sepExists_intro _ ckPad)
    exact pure_sepConj_intro_left ⟨by bv_omega, hckPad⟩ Entails.rfl
  sep_rw [hck]; sep_cancel

private theorem split_someScBytes {p : BitVec 64} (sc : SenderChain) (hp : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full (someScBytes sc) =
      (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
        PrivateKeyAt (p + 36#64) .full sc.ratchetKey.privateKey ∗
        ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToU32 (p + 100#64) .full sc.chainKey.index) := by
  have hp1 : (p + 4#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hp2 : (p + 68#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
  have hp3 : (p + 4#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp4 : (p + 36#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [← optSenderChain_some_eq sc hp]
  dsimp only [OptSenderChainAt, LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt,
    ChainKeyAt, PublicKeyAt, PrivateKeyAt]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
    pure_eq_emp hp, pure_eq_emp hp1, pure_eq_emp hp2, pure_eq_emp hp3, pure_eq_emp hp4, emp_sepConj]

private theorem split_ptsTo_104 {p : BitVec 64} {bs : List (BitVec 8)} (h104 : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  unfold ptsToU64
  have step16 : ∀ (q : BitVec 64) (k : Nat), k + 16 ≤ 104 →
      ptsTo q .full (bs.drop k) =
        (ptsTo q .full ((bs.drop k).take 16) ∗ ptsTo (q + 16#64) .full (bs.drop (k + 16))) := by
    intro q k hk; conv_lhs => rw [← List.take_append_drop 16 (bs.drop k)]
    rw [ptsTo_append (by simp [h104]; omega), List.length_take_of_le (by simp [h104]; omega),
        List.drop_drop]
  repeat rw [leBytes128_word128OfBytesLE (by omega)]
  rw [leBytes64_word64OfBytesLE (by omega)]
  conv_lhs => rw [← List.drop_zero (l := bs)]
  rw [step16 p 0 (by decide), step16 _ 16 (by decide), step16 _ 32 (by decide),
      step16 _ 48 (by decide), step16 _ 64 (by decide), step16 _ 80 (by decide)]
  simp only [List.drop_zero, BitVec.add_assoc, BitVec.reduceAdd,
    show (bs.drop 96).take 8 = bs.drop 96 by rw [List.take_of_length_le (by simp [h104])]]

private theorem vecChain_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧ buf.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else ProtoChainSliceOwn block buf .full chs ∗
          ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block buf (104 * cap)) := by
  unfold VecProtoChainOwn; simp only [↓reduceIte]; exact Entails.rfl

private def trApplyCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoTripleApplyMachCFG.symSigs [
    fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr cap pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ pkPtr dqPk pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec m pkPtr dqPk pk pa sa),
    fun s => ∃ sretPtr skPtr dqSk sk pa sa, s = abiCallSpecSret 1 0 (privateKeySerializeSpec m sretPtr skPtr dqSk sk pa sa),
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ hdrPtr chs pa sa, s = abiCallSpec 1 0 (dropGlueVecChainSpec m.Heap m.Block hdrPtr chs pa sa m.freeStackNeed),
    fun s => ∃ hdrPtr mks pa sa, s = abiCallSpec 1 0 (dropGlueVecMkSpec m.Heap m.Block hdrPtr mks pa sa m.freeStackNeed),
    fun _ => False
  ]

private theorem forget_opt_none {p : BitVec 64} {tail : List (BitVec 8)} {n : Nat}
    (ht : tail.length = n) (hbd : 8 + n ≤ 2 ^ 64) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p (8 + n) := by
  refine Entails.trans (sepConj_mono (ptsToU64_to_uninit p vecNoneNicheWord) (ptsTo_to_uninit ht))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (ptsToUninit_merge2 rfl hbd)))

private theorem trApplyCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (subStack : Nat)
    (hstack : max (32 + m.mallocStackNeed) (96 + m.freeStackNeed) ≤ subStack)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CalleeAbiEnv onExit trApplyToSessionStateAtom pl ctx subStack
      protoTripleApplyMachCFG.symSigs (trApplyCallees m) protoTripleApplyMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; cal_ok calleeEntryOk_abi, hpl, trApplyToSessionStateAtom, ⟨pa, sa, hs⟩, hs,
      rdlAllocSpec, rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm
  | 1 => cases h; cal_ok calleeEntryOk_abi, hpl, trApplyToSessionStateAtom, ⟨p, c, pa, sa, hs⟩, hs,
      freeBlockNoRefundSpec, dealloc_no_refund_in_runtime_ctx m p c pa sa hpl hrt hm
  | 2 => cases h; cal_ok calleeEntryOk_abi, hpl, trApplyToSessionStateAtom, hs, hs,
      rustNoAllocShimSpec, rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt
  | 3 => cases h; cal_ok calleeEntryOk_abi, hpl, trApplyToSessionStateAtom, ⟨p, dq, pk, pa, sa, hs⟩, hs,
      publicKeySerializeSpec, public_key_serialize_sym_ok m p dq pk pa sa hpl rt hcore hrt hm
  | 4 => cases h; cal_ok calleeEntryOk_abi_sret, hpl, trApplyToSessionStateAtom, ⟨sr, skP, dq, sk, pa, sa, hs⟩, hs,
      privateKeySerializeSpec, private_key_serialize_sym_ok m sr skP dq sk pa sa hpl rt hcore hrt hm
  | 5 => cases h; cal_ok calleeEntryOk_abi, hpl, trApplyToSessionStateAtom, ⟨dq, bs, hs⟩, hs,
      memcpyUninitSpec, memcpy_in_rt dq bs hpl hrt
  | 6 => cases h; cal_ok calleeEntryOk_abi_atom, hpl, trApplyToSessionStateAtom, ⟨p, chs, pa, sa, hs⟩, hs,
      dropGlueVecChainSpec, drop_glue_vec_chain_atom_ok m p chs pa sa hpl hdrop hrt hm
  | 7 => cases h; cal_ok calleeEntryOk_abi_atom, hpl, trApplyToSessionStateAtom, ⟨p, mks, pa, sa, hs⟩, hs,
      dropGlueVecMkSpec, drop_glue_vec_message_key_atom_ok m p mks pa sa hpl hdrop hrt hm
  | 8 => cases h; exact calleeEntryOk_data
  | _ + 9 => simp at h

private structure ApplyEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  m : MallocngIface onExit pl
  ab : VDec.IR.AllocaId → BitVec 64
  trPtr : BitVec 64
  statePtr : BitVec 64
  tr : TripleRatchet (List (BitVec 8))
  rcChs : List ProtoChainData
  sd : ProtoSessionData
  physAvail : Nat
  slotsAvail : Nat
  physNeed : Nat
  slotsNeed : Nat
  hst344 : statePtr.toNat + 344 ≤ 2 ^ 64

private def trApplyPostGoalProto {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (A : ApplyEnv onExit pl) : List Val → SepProp
  | [] =>
    (|==> ∃ₛ pa sa : Nat,
      ⌜A.physAvail - A.physNeed ≤ pa ∧ A.slotsAvail - A.slotsNeed ≤ sa⌝ ∗
      ptsToUninit A.trPtr 264 ∗
      SessionStructureOwn A.m.Block A.statePtr .full { applyTrProto A.tr A.sd with receiverChains := A.rcChs } ∗
      A.m.Heap pa sa) ∗ ptsToUninit (A.ab 0) 128 ∗ emp
  | _ => ⌜False⌝ ∗ ptsToUninit (A.ab 0) 128 ∗ emp

local macro "ir_drop_vec_buf" "(" m:term "," cap:ident "," buf:term "," bs:term ","
    hle:term "," hbd:term "," pa:term "," sa:term "," blk:term ","
    prep:tactic "," tail:tactic ")" : tactic => `(tactic| (
  by_cases h0 : $cap = 0
  · subst h0; simp only [↓reduceIte]
    ir_branch hb; swap; · exfalso; simp at hb
    $prep; $tail
  · simp only [h0, ↓reduceIte]
    have hnz := ofNat64_ne_zero (by omega) h0
    ir_branch hb; · exfalso; rw [hnz] at hb; nomatch hb
    $prep
    ir_blk $blk
    ir_sep_apply (vecBuf_clear $buf $cap $bs $hle $hbd)
    ir_call (freeBlockNoRefundSpec ($m).Heap ($m).Block $buf $cap $pa $sa ($m).freeStackNeed)
    ir_steps; $tail))

local macro "ir_alloc_u8" "(" m:term "," pa:term "," sa:term "," hp:tactic "," hs:tactic ","
    outBuf:ident "," hNe:ident "," hBd:ident ")" : tactic => `(tactic| (
  ir_call rustNoAllocShimSpec; ir_steps
  ir_call (rdlAllocSpec ($m).Heap ($m).Block $pa $sa ($m).mallocStackNeed) with $outBuf
  swap; · refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
          · (try simp only [show (BitVec.zeroExtend 64 (33#32 : BitVec 32)).toNat = 33 from rfl,
              show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl,
              show (33#64 : BitVec 64).toNat = 33 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl]); $hp
          · (try simp only [show (BitVec.zeroExtend 64 (33#32 : BitVec 32)).toNat = 33 from rfl,
              show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl,
              show (33#64 : BitVec 64).toNat = 33 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl]); $hs
  ir_pure_left ⟨$hNe, _, _, $hBd⟩; ir_steps
  ir_branch hoom; · exfalso; simp only [$hNe:ident, beq_iff_eq] at hoom))

private abbrev ScWand {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (A : ApplyEnv onExit pl) (w21 w22 w23 w24 w25 w28 : BitVec 64) (WandRes : SepProp) : Prop :=
  ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
    (WandRes ∗ ScWords A.statePtr w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
      OptProtoChainOwn A.m.Block (A.statePtr + 0x90#64) .full (A.tr.ratchet.senderChain.map .ofSenderChain)

private theorem hb16_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (A : ApplyEnv onExit pl) (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : A.physAvail - A.physNeed ≤ pa) (hsa : A.slotsAvail - A.slotsNeed ≤ sa)
    (hwand : ScWand A w21 w22 w23 w24 w25 w28 WandRes) {tailGoal : List Val → SepProp} :
    IRReaches protoTripleApplyIR (trApplyCallees A.m) A.ab (trApplyPostGoalProto A) 16
      [.i64 A.statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 A.trPtr]
      (TrMidFrameProto pl A.m.Block (A.ab 0) A.trPtr A.statePtr A.tr A.rcChs A.sd ∗
        ptsToUninit (A.statePtr + 0x90#64) 104 ∗ WandRes ∗ A.m.Heap pa sa) (tailPost := tailGoal) := by
  rcases A with ⟨m, ab, trPtr, statePtr, tr, rcChs, sd, physAvail, slotsAvail, physNeed, slotsNeed, hst344⟩
  dsimp only at hpa hsa
  have hsym8 : (trApplyCallees m).symAddr 8 = pl.atomAddr cst16_off3b0AtomId := by
    simp [trApplyCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoTripleApplyMachCFG]
  have hsplit104 : ptsToUninit (statePtr + 0x90#64) 104 =
      (ptsToUninit (statePtr + 0x90#64) 100 ∗ ptsToUninit (statePtr + 0xf4#64) 4) := by
    rw [ptsToUninit_add (m := 100) (n := 4) (by decide)]; bv_add
  dsimp only [TrMidFrameProto, TrApplyCore]
  ir_sep_rw [hsplit104]; ir_blk protoTripleApply_ir_16
  rw [hsym8, cst16_off3b0_le128, show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl,
      show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl,
      ← ptsPair (statePtr + 208#64)]
  bv_add
  ir_materialize_uninit (statePtr + 0xf4#64), ckPad, hckPad
  have hsc := hwand ckPad hckPad; dsimp only [ScWords] at hsc; ir_sep_apply hsc
  ir_call (dropGlueVecChainSpec m.Heap m.Block (statePtr + 0x48#64) sd.receiverChains pa sa m.freeStackNeed)
  ir_open_inv (vecChain_open m.Block trPtr rcChs) as [rcCap, rcBuf, _, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd]
  ir_open_inv (rustVec_open m.Block (statePtr + 0x78#64) sd.pqRatchetState)
    as [oldPqCap, oldPqBuf, hpqState24, holdPqLe, holdPq63, holdPqNe, holdPqBnd]
  ir_steps
  have hpack_rc := pack_vecChain (block := m.Block) (hdrPtr := statePtr + 0x48#64) (buf := rcBuf)
    (cap := rcCap) (chs := rcChs) (by bv_omega) hrcLe hrc63 hrc104 hrcNe hrcAl hrcBnd
  have hrc_pair := ptsTo_le128_u64_pair (statePtr + 0x48#64) (BitVec.ofNat 64 rcCap) rcBuf
  bv_add_at(hrc_pair)
  have hb18 : IRReaches protoTripleApplyIR (trApplyCallees m) ab
      (trApplyPostGoalProto ⟨m, ab, trPtr, statePtr, tr, rcChs, sd, physAvail, slotsAvail, physNeed, slotsNeed, hst344⟩) 18
      [.i64 trPtr, .i64 (statePtr + 0x78#64)]
      (TrApplyCore pl m.Block (ab 0) trPtr statePtr tr sd ∗ ptsToUninit trPtr 24 ∗
        VecProtoChainOwn m.Block (statePtr + 0x48#64) .full rcChs ∗
        ptsToUninit (statePtr + 0x78#64) 24 ∗
        OptProtoChainOwn m.Block (statePtr + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
        m.Heap pa sa) (tailPost := tailGoal) := by
    dsimp only [TrApplyCore]
    ir_open_inv (rustVec_open m.Block (trPtr + 0xb0#64) tr.pqrState)
      as [pqCap, pqBuf, _, hpqLe, hpq63, hpqNe, hpqBnd]
    ir_blk protoTripleApply_ir_18
    have hpq_pair := ptsTo_le128_u64_pair (statePtr + 0x78#64) (BitVec.ofNat 64 pqCap) pqBuf
    have hpack_pq := pack_rustVecU8 (block := m.Block) (hdrPtr := statePtr + 0x78#64) (buf := pqBuf)
      (cap := pqCap) (v := tr.pqrState) hpqState24 hpqLe hpq63 hpqNe hpqBnd
    have hf_tr_pq := forget_hdr24 (trPtr + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf (BitVec.ofNat 64 tr.pqrState.length)
    have hmerge_tr : (ptsToUninit trPtr 24 ∗ ptsToUninit (trPtr + 0x18#64) 152 ∗
        ptsToUninit (trPtr + 0xb0#64) 24 ∗ ptsToUninit (trPtr + 0xc8#64) 64) ⊢ ptsToUninit trPtr 264 :=
      Entails.of_eq (ptsToUninit_split4 (p := trPtr) (a := 24) (b := 152) (c := 24) (d := 64) (by decide)).symm
    dsimp only [trApplyPostGoalProto]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpq_pair hpack_pq hf_tr_pq ⊢
    rw [sepConj_emp]; sep_rw [hpq_pair, hpack_pq]
    sep_frame; sep_rw [hf_tr_pq]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa); refine Entails.trans ?_ (sepExists_intro _ sa)
    refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
    unfold SessionStructureOwn TrSessionFrame applyTrProto
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hst344 Entails.rfl)))
    sep_rw [hmerge_tr]; sep_cancel
  have hf_pq := forget_hdr24 (statePtr + 0x78#64) (BitVec.ofNat 64 oldPqCap) oldPqBuf (BitVec.ofNat 64 sd.pqRatchetState.length)
  have hf_tr_rc := forget_hdr24 trPtr (BitVec.ofNat 64 rcCap) rcBuf (BitVec.ofNat 64 rcChs.length)
  bv_add_at(hpack_rc, hf_pq)
  ir_drop_vec_buf(m, oldPqCap, oldPqBuf, sd.pqRatchetState, holdPqLe, holdPqBnd, pa, sa,
    protoTripleApply_ir_17,
    (simp only [BitVec.add_assoc]; ir_sep_rw [hrc_pair]; ir_sep_apply hpack_rc; ir_sep_apply hf_tr_rc),
    (ir_sep_apply hf_pq; exact IRReaches.conseq (by dsimp only [TrApplyCore]; sep_cancel) hb18))

private theorem hb8_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (A : ApplyEnv onExit pl) (w21 w22 w23 w24 w25 w28 : BitVec 64) (pa sa : Nat) (WandRes : SepProp)
    (hpa : A.physAvail - A.physNeed ≤ pa) (hsa : A.slotsAvail - A.slotsNeed ≤ sa)
    (hwand : ScWand A w21 w22 w23 w24 w25 w28 WandRes) {tailGoal : List Val → SepProp} :
    IRReaches protoTripleApplyIR (trApplyCallees A.m) A.ab (trApplyPostGoalProto A) 8
      [.i64 A.statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 A.trPtr]
      (TrMidFrameProto pl A.m.Block (A.ab 0) A.trPtr A.statePtr A.tr A.rcChs A.sd ∗
        OptProtoChainOwn A.m.Block (A.statePtr + 0x90#64) .full A.sd.senderChain ∗ WandRes ∗ A.m.Heap pa sa)
      (tailPost := tailGoal) := by
  have h16 := hb16_proto_ok (tailGoal := tailGoal) A w21 w22 w23 w24 w25 w28 pa sa WandRes hpa hsa hwand
  rcases A with ⟨m, ab, trPtr, statePtr, tr, rcChs, sd, physAvail, slotsAvail, physNeed, slotsNeed, hst344⟩
  dsimp only at hpa hsa
  cases hosc : sd.senderChain with
  | none =>
    dsimp only [OptProtoChainOwn]; ir_exists tail96; ir_pure_left ⟨_hb90, htail96⟩
    bv_add
    ir_blk protoTripleApply_ir_8; ir_branch hb; swap; · exfalso; simp [vecNoneNicheWord] at hb
    have hf := forget_opt_none (p := statePtr + 0x90#64) htail96 (by decide)
    bv_add_at(hf)
    ir_sep_apply hf; exact IRReaches.conseq (by sep_cancel) h16
  | some oldCh =>
    dsimp only [OptProtoChainOwn, ProtoChainOwn]; ir_pure_left _hb90
    bv_add
    ir_open_inv (rustVec_open m.Block (statePtr + 0x90#64) oldCh.senderRatchetKey)
      as [pCap, pBuf, _, hpLe, hp63, hpNe, hpBd]
    ir_blk protoTripleApply_ir_8
    ir_branch hb; · exfalso; rw [AtomSep.addPState_z, ofNat64_add_one_ne_zero hp63] at hb; cases hb
    let goal := trApplyPostGoalProto ⟨m, ab, trPtr, statePtr, tr, rcChs, sd, physAvail, slotsAvail, physNeed, slotsNeed, hst344⟩
    let args : List Val := [.i64 statePtr, .i64 w21, .i64 w22, .i64 w23, .i64 w24, .i64 w25, .i64 w28, .i64 trPtr]
    let mf := TrMidFrameProto pl m.Block (ab 0) trPtr statePtr tr rcChs sd
    let reach (b : Nat) (P : SepProp) : Prop :=
      IRReaches protoTripleApplyIR (trApplyCallees m) ab goal b args (mf ∗ P ∗ WandRes ∗ m.Heap pa sa) (tailPost := tailGoal)
    have hb15 : reach 15 (ptsToUninit (statePtr + 0x90#64) 48 ∗
        VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
        ptsToUninit (statePtr + 0xd8#64) 32) := by
      dsimp only [reach, args]; ir_blk protoTripleApply_ir_15
      ir_call (dropGlueVecMkSpec m.Heap m.Block (statePtr + 0xc0#64) oldCh.messageKeys pa sa m.freeStackNeed)
      ir_steps
      have hm104 : (ptsToUninit (statePtr + 0x90#64) 48 ∗ ptsToUninit (statePtr + 0xc0#64) 24 ∗
          ptsToUninit (statePtr + 0xd8#64) 32) ⊢ ptsToUninit (statePtr + 0x90#64) 104 :=
        Entails.of_eq (by simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd] using
          (ptsToUninit_split3 (p := statePtr + 0x90#64) (a := 48) (b := 24) (c := 32) (by decide)).symm)
      exact IRReaches.conseq (by sep_rw [hm104]; sep_cancel) h16
    have hb13 : reach 13 (ptsToUninit (statePtr + 0x90#64) 48 ∗
        VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
        OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey) := by
      dsimp only [reach, args]
      cases hck : oldCh.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists t24; ir_pure_left ⟨_hbd8, ht24⟩
        bv_add
        ir_blk protoTripleApply_ir_13; ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
        have hf := forget_opt_none (p := statePtr + 0xd8#64) ht24 (by decide)
        bv_add_at(hf)
        ir_sep_apply hf; exact IRReaches.conseq (by sep_cancel) hb15
      | some oldCk =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists ckP; ir_pure_left ⟨_hbd8, hckP⟩
        bv_add
        ir_open_inv (rustVec_open m.Block (statePtr + 0xd8#64) oldCk.key)
          as [cCap, cBuf, _, hcLe, hc63, hcNe, hcBd]
        ir_blk protoTripleApply_ir_13
        have hf_ck := forget_ck32 (statePtr + 0xd8#64) (BitVec.ofNat 64 cCap) cBuf (BitVec.ofNat 64 oldCk.key.length) oldCk.index ckP hckP
        bv_add_at(hf_ck)
        by_cases hc0 : cCap = 0
        · subst hc0; simp only [↓reduceIte]
          ir_branch hb; swap; · exfalso; exact absurd hb (by decide)
          simp only [BitVec.add_assoc]; ir_sep_apply hf_ck
          exact IRReaches.conseq (by sep_cancel) hb15
        · simp only [hc0, ↓reduceIte]
          ir_branch hb
          · exfalso
            have hcond := AtomSep.conditionHolds_LT_subPState (BitVec.ofNat 64 cCap) 1#64
            have hlt : BitVec.slt (BitVec.ofNat 64 cCap) 1#64 = true := by
              rw [← hcond]; simpa [Arm64.ConditionHolds, AtomSep.subPState_n] using hb
            exact hc0 ((slt_one_eq_true_iff hc63).mp hlt)
          ir_blk protoTripleApply_ir_14
          ir_sep_apply (vecBuf_clear cBuf cCap oldCk.key hcLe hcBd)
          ir_call (freeBlockNoRefundSpec m.Heap m.Block cBuf cCap pa sa m.freeStackNeed)
          ir_steps; simp only [BitVec.add_assoc]; ir_sep_apply hf_ck
          exact IRReaches.conseq (by sep_cancel) hb15
    have hb11 : reach 11 (ptsToUninit (statePtr + 0x90#64) 24 ∗
        RustVecU8Own m.Block (statePtr + 0xa8#64) .full oldCh.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (statePtr + 0xc0#64) .full oldCh.messageKeys ∗
        OptProtoChainKeyOwn m.Block (statePtr + 0xd8#64) .full oldCh.chainKey) := by
      dsimp only [reach, args]
      ir_open_inv (rustVec_open m.Block (statePtr + 0xa8#64) oldCh.senderRatchetKeyPrivate)
        as [sCap, sBuf, _, hsLe, hs63, hsNe, hsBd]
      ir_blk protoTripleApply_ir_11
      have hf_s := forget_hdr24 (statePtr + 0xa8#64) (BitVec.ofNat 64 sCap) sBuf (BitVec.ofNat 64 oldCh.senderRatchetKeyPrivate.length)
      bv_add_at(hf_s)
      ir_drop_vec_buf(m, sCap, sBuf, oldCh.senderRatchetKeyPrivate, hsLe, hsBd, pa, sa,
        protoTripleApply_ir_12, skip,
        (ir_sep_apply hf_s; exact IRReaches.conseq (by
          sep_rw [ptsToUninit_merge2 (p := statePtr + 0x90#64) (q := statePtr + 0xa8#64) (m := 24) (n := 24) (by bv_omega) (by decide)]
          sep_cancel) hb13))
    ir_blk protoTripleApply_ir_9
    have hf_p := forget_hdr24 (statePtr + 0x90#64) (BitVec.ofNat 64 pCap) pBuf (BitVec.ofNat 64 oldCh.senderRatchetKey.length)
    bv_add_at(hf_p)
    ir_drop_vec_buf(m, pCap, pBuf, oldCh.senderRatchetKey, hpLe, hpBd, pa, sa,
      protoTripleApply_ir_10, skip,
      (simp only [BitVec.add_assoc]; ir_sep_apply hf_p; exact IRReaches.conseq (by sep_cancel) hb11))

private theorem hb3_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (A : ApplyEnv onExit pl) (newRkBuf oldRkBuf : BitVec 64) (sc : SenderChain) (oldRkCap : Nat)
    (hab0_bd : (A.ab 0).toNat + 128 ≤ 2 ^ 64) (hab0_mod16 : (A.ab 0).toNat % 16 = 0)
    (htr264 : A.trPtr.toNat + 264 ≤ 2 ^ 64)
    (hrkState24 : (A.statePtr + 0x30#64).toNat + 24 ≤ 2 ^ 64)
    (hnewRkNe : newRkBuf ≠ 0#64) (hnewRkBd : newRkBuf.toNat + 32 ≤ 2 ^ 64)
    (hsc_eq : A.tr.ratchet.senderChain = some sc)
    (hphys : trApplyPhysNeed ≤ A.physNeed) (hslots : trApplySlotsNeed ≤ A.slotsNeed)
    (hpa_need : A.physNeed ≤ A.physAvail) (hsa_need : A.slotsNeed ≤ A.slotsAvail)
    {tailGoal : List Val → SepProp} :
    IRReaches protoTripleApplyIR (trApplyCallees A.m) A.ab (trApplyPostGoalProto A) 3
      [.i64 A.statePtr, .i64 (BitVec.zeroExtend 64 A.tr.ratchet.previousCounter), .i64 newRkBuf, .i64 A.trPtr]
      (ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗
        ptsTo (A.ab 0) .full (someScBytes sc) ∗ ptsToUninit (A.ab 0 + 104#64) 24 ∗
        VecProtoChainOwn A.m.Block A.trPtr .full A.rcChs ∗
        ptsTo (A.trPtr + 0x18#64) .full (someScBytes sc) ∗ ptsToUninit (A.trPtr + 0x80#64) 48 ∗
        RustVecU8Own A.m.Block (A.trPtr + 0xb0#64) .full A.tr.pqrState ∗ ptsToUninit (A.trPtr + 0xc8#64) 64 ∗
        TrSessionFrame A.m.Block A.statePtr A.sd ∗
        ptsToU64 (A.statePtr + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗
        ptsToU64 (A.statePtr + 0x38#64) .full oldRkBuf ∗
        ptsToU64 (A.statePtr + 0x40#64) .full (BitVec.ofNat 64 A.sd.rootKey.length) ∗
        ptsTo newRkBuf .full (keyToBytes32 A.tr.ratchet.rootKey) ∗ A.m.Block newRkBuf 32 ∗
        VecProtoChainOwn A.m.Block (A.statePtr + 0x48#64) .full A.sd.receiverChains ∗
        RustVecU8Own A.m.Block (A.statePtr + 0x78#64) .full A.sd.pqRatchetState ∗
        OptProtoChainOwn A.m.Block (A.statePtr + 0x90#64) .full A.sd.senderChain ∗
        ptsToU32 (A.statePtr + 0x14c#64) .full A.sd.previousCounter ∗
        A.m.Heap (A.physAvail - mallocPhysCost 32) (A.slotsAvail - mallocSlotsCost 32))
      (tailPost := tailGoal) := by
  rcases A with ⟨m, ab, trPtr, statePtr, tr, rcChs, sd, physAvail, slotsAvail, physNeed, slotsNeed, hst344⟩
  dsimp only at hphys hslots hpa_need hsa_need ⊢
  set pa1 := physAvail - mallocPhysCost 32; set sa1 := slotsAvail - mallocSlotsCost 32
  have hbud_p : 4 * mallocPhysCost 32 + 2 * mallocPhysCost 33 ≤ physNeed := by
    dsimp only [trApplyPhysNeed] at hphys; omega
  have hbud_s : 4 * mallocSlotsCost 32 + 2 * mallocSlotsCost 33 ≤ slotsNeed := by
    dsimp only [trApplySlotsNeed] at hslots; omega
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  ir_sep_rw [split_someScBytes (p := ab 0) sc (by bv_omega)]
  ir_blk protoTripleApply_ir_3
  rw [ze64_trunc32, show BitVec.zeroExtend 64 (32#32 : BitVec 32) = 32#64 from rfl]
  ir_branch hb; · exfalso; exact absurd hb (by decide)
  have hpack_rk := pack_rustVecU8_exact (block := m.Block) (hdrPtr := statePtr + 0x30#64)
    (buf := newRkBuf) (v := keyToBytes32 tr.ratchet.rootKey) hrkState24 (by omega) (by omega) hnewRkNe (by omega)
  rw [hrk32] at hpack_rk; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rk ⊢
  ir_sep_apply hpack_rk
  ir_blk protoTripleApply_ir_4
  rw [orr_4_of_align16 hab0_mod16]
  have hp2_p : mallocPhysCost 33 ≤ pa1 := by omega
  have hp2_s : mallocSlotsCost 33 ≤ sa1 := by omega
  let pubBs := sc.ratchetKey.publicKey.serialize
  let privBs := sc.ratchetKey.privateKey.bytes.toList
  let ckBs := keyToBytes32 sc.chainKey.key
  ir_call (publicKeySerializeSpec m (ab 0 + 4#64) .full sc.ratchetKey.publicKey pa1 sa1) with boxPubPtr boxPubLen
  dsimp only [BoxSliceRegsOwn]
  have hpubLen33 : pubBs.length = 33 := by
    simp [pubBs, PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  ir_pure_left ⟨_, hboxPubNe, hboxPubBd, hboxPubLen⟩
  rw [show sc.ratchetKey.publicKey.serialize = pubBs from rfl, hpubLen33] at hboxPubLen hboxPubBd ⊢
  simp only [show (33 = 0) = False from by decide, ↓reduceIte]; subst boxPubLen
  ir_steps; ir_branch hb4; swap; · exfalso; simp at hb4
  ir_blk protoTripleApply_ir_19; ir_branch hb19; · exfalso; simp at hb19
  ir_blk protoTripleApply_ir_20
  set pa2 := pa1 - mallocPhysCost 33; set sa2 := sa1 - mallocSlotsCost 33
  ir_alloc_u8(m, pa2, sa2, omega, omega, newPubBuf, hnewPubNe, hnewPubBd)
  ir_blk protoTripleApply_ir_21
  ir_call (memcpyUninitSpec .full pubBs) with _mc1; ir_steps
  set pa3 := pa2 - mallocPhysCost 33; set sa3 := sa2 - mallocSlotsCost 33
  ir_call (privateKeySerializeSpec m (ab 0 + 104#64) (ab 0 + 36#64) .full sc.ratchetKey.privateKey pa3 sa3)
  swap; · exact ⟨rfl, rfl, by bv_omega, by omega, by omega⟩
  ir_open_inv (rustVec_open m.Block (ab 0 + 104#64) privBs)
    as [privCap, privBuf, _, hprivLe, hpriv63, hprivNe, hprivBd]
  have hprivLen32 : privBs.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  rw [hprivLen32] at hprivLe ⊢
  have hprivCapNz : privCap ≠ 0 := by omega
  simp only [hprivCapNz, ↓reduceIte]; ir_steps
  ir_branch hb21; swap; · exfalso; simp at hb21
  ir_blk protoTripleApply_ir_25; ir_branch hb25; · exfalso; simp at hb25
  ir_blk protoTripleApply_ir_26
  set pa4 := pa3 - mallocPhysCost 32; set sa4 := sa3 - mallocSlotsCost 32
  ir_alloc_u8(m, pa4, sa4, omega, omega, newPrivBuf, hnewPrivNe, hnewPrivBd)
  ir_blk protoTripleApply_ir_27
  ir_call (memcpyUninitSpec .full privBs) with _mc2
  swap; · exact ⟨by rw [hprivLen32]; rfl, hnewPrivBd, by rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩
  ir_steps
  set pa5 := pa4 - mallocPhysCost 32; set sa5 := sa4 - mallocSlotsCost 32
  ir_alloc_u8(m, pa5, sa5, omega, omega, newCkBuf, hnewCkNe, hnewCkBd)
  rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hnewCkBd ⊢
  have hck32 : ckBs.length = 32 := by simp [ckBs, keyToBytes32]
  have htr_sc_split := split_someScBytes (p := trPtr + 0x18#64) sc (by bv_omega)
  have htr_ck_split := loadPairQ_32 (p := trPtr + 0x5c#64) hck32
  bv_add_at(htr_sc_split, htr_ck_split)
  ir_sep_rw [htr_sc_split, htr_ck_split]
  ir_blk protoTripleApply_ir_28
  have hprivNz := ofNat64_ne_zero (by omega) hprivCapNz
  ir_branch hb28; · exfalso; rw [hprivNz] at hb28; cases hb28
  simp only [q_idem]; ir_sep_rw [(loadPairQ_32 (p := newCkBuf) hck32).symm]
  ir_blk protoTripleApply_ir_29
  have hprivClr := vecBuf_clear privBuf privCap privBs (by omega) hprivBd
  rw [hprivLen32] at hprivClr; ir_sep_apply hprivClr
  set pa6 := pa5 - mallocPhysCost 32; set sa6 := sa5 - mallocSlotsCost 32
  ir_call (freeBlockNoRefundSpec m.Heap m.Block privBuf privCap pa6 sa6 m.freeStackNeed)
  ir_steps; ir_blk protoTripleApply_ir_30; ir_branch hb30; · exfalso; simp at hb30
  ir_blk protoTripleApply_ir_31
  ir_sep_apply (ptsTo_to_uninit (p := boxPubPtr) (n := 33) hpubLen33)
  ir_call (freeBlockNoRefundSpec m.Heap m.Block boxPubPtr 33 pa6 sa6 m.freeStackNeed)
  ir_steps
  ir_sep_rw [← htr_ck_split, ← htr_sc_split]
  ir_sep_apply (ptsTo_to_uninit (p := trPtr + 0x18#64) (n := 104) (someScBytes_len sc))
  ir_sep_rw [← split_someScBytes (p := ab 0) sc (by bv_omega)]
  ir_sep_apply (ptsTo_to_uninit (p := ab 0) (n := 104) (someScBytes_len sc))
  ir_sep_apply (forget_hdr24 (ab 0 + 104#64) (BitVec.ofNat 64 privCap) privBuf 32#64)
  have hm128 := ptsToUninit_merge2 (p := ab 0) (q := ab 0 + 104#64) (m := 104) (n := 24) (by bv_omega) (by decide)
  have hm152 := ptsToUninit_merge2 (p := trPtr + 0x18#64) (q := trPtr + 0x80#64) (m := 104) (n := 48) (by bv_omega) (by decide)
  let WandRes : SepProp :=
    ptsTo newPubBuf .full pubBs ∗ m.Block newPubBuf 33 ∗
    ptsTo newPrivBuf .full privBs ∗ m.Block newPrivBuf 32 ∗
    ptsTo newCkBuf .full ckBs ∗ m.Block newCkBuf 32
  exact IRReaches.conseq (by dsimp only [TrMidFrameProto, TrApplyCore, WandRes]; sep_rw [hm128, hm152]; sep_cancel)
    (hb8_proto_ok ⟨m, ab, trPtr, statePtr, tr, rcChs, sd, physAvail, slotsAvail, physNeed, slotsNeed, hst344⟩
      33#64 newPubBuf 32#64 newPrivBuf newCkBuf (BitVec.zeroExtend 64 sc.chainKey.index)
      pa6 sa6 WandRes (by dsimp only [pa6]; omega) (by dsimp only [sa6]; omega)
      fun ckPad hckPad => by
        rw [hsc_eq, ze64_trunc32]; dsimp only [WandRes, Option.map]
        exact Entails.trans (by sep_perm) (pack_some_sc (block := m.Block) (sc := sc) hst344 hckPad
          hnewPubNe (by rw [show (33#64 : BitVec 64).toNat = 33 from rfl] at hnewPubBd; omega)
          hnewPrivNe (by rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hnewPrivBd; omega)
          hnewCkNe (by omega)))

/-- `TripleRatchet::apply_to_session_state` (`P119`) generalized to arbitrary `rcChs`
(`senderChain = some sc`). -/
theorem tr_apply_to_session_state_proto_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rcChs : List ProtoChainData)
    (sd : ProtoSessionData) (sc : SenderChain)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateProtoSpec m.Heap m.Block trPtr statePtr tr rcChs sd sc
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  dsimp only [trApplyToSessionStateSym]; rw [hpl.sym_39]
  have hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
    Entails.trans hsess (Entails.trans (by unfold ProtocolSessionCoreCtx; sep_cancel)
      (Entails.trans (ro_alias_cst16_off3b0 hpl) (cst16_off3b0_extract pl)))
  set spec := trApplyToSessionStateProtoSpec m.Heap m.Block trPtr statePtr tr rcChs sd sc
    physAvail slotsAvail physNeed slotsNeed stackNeed
  set specC : AbiSpec :=
    { stackNeed := spec.stackNeed
      pre := fun rb => ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes ∗ spec.pre rb
      post := fun rb rb' => |==> spec.post rb rb' }
  set subStack := stackNeed - 224
  have hsub_le : max (32 + m.mallocStackNeed) (96 + m.freeStackNeed) ≤ subStack := by
    dsimp only [subStack, trApplyStackNeed] at hstack ⊢; omega
  have hsub_pos : 0 < subStack := by omega
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hcst3b0) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    trApplyToSessionStateAtom protoTripleApplyMachCFG protoTripleApplyHints protoTripleApplyIR
    (trApplyCallees m) specC 2 0 subStack
    hcode protoTripleApply_decompiled protoTripleApply_all64 rfl rfl rfl
    (by dsimp only [specC, spec, trApplyToSessionStateProtoSpec, subStack, protoTripleApplyHints]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (trApplyCallees_ok m subStack hsub_le hpl rt hcore hdrop hrt hm) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abi2 fun ab a0 a1 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoTripleApplyIR.allocas 0 = ptsToUninit (ab 0) 128 ∗ emp from rfl]
  conv => enter [7]; dsimp only [specC, spec, trApplyToSessionStateProtoSpec]
  ir_pure_left ⟨hv0, hv1, hsc_eq, hpa_need, hsa_need⟩
  subst a0 a1
  have hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64 := by
    have h := (hab.1 0 128 (by simp [protoTripleApplyIR])).2; dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_mod16 : (ab 0).toNat % 16 = 0 := hab.2.mod16 (i := 0) (off := 0) (by decide)
  conv => enter [7]; dsimp only [TripleRatchetOwnProto, RatchetStateOwnProto, SessionStructureOwn]
  ir_exists padRs; ir_pure_left ⟨_htr176, hpadRs4⟩; ir_pure_left htr264; ir_pure_left hst344
  let A : ApplyEnv onExit pl := ⟨m, ab, trPtr, statePtr, tr, rcChs, sd, physAvail, slotsAvail, physNeed, slotsNeed, hst344⟩
  have hpost_eq : (fun rv => abiCallPost specC [.i64 trPtr, .i64 statePtr] 0 rv ∗
      (ptsToUninit (ab 0) 128 ∗ emp)) = trApplyPostGoalProto A := by
    funext rv; cases rv <;> rfl
  rw [hpost_eq]
  ir_sep_apply (tr_forget_iks tr htr264); rw [hsc_eq]
  ir_sep_rw [optSenderChain_some_eq (p := trPtr + 0x18#64) sc (by bv_omega)]
  have hsplit_tr := split_ptsTo_104 (p := trPtr + 0x18#64) (someScBytes_len sc)
  bv_add_at(hsplit_tr)
  ir_sep_rw [hsplit_tr]; ir_alloca_split (ab 0), [32, 32, 32, 8, 24]
  ir_blk protoTripleApply_ir_0
  have hrk_phys : mallocPhysCost 32 ≤ physAvail := by dsimp only [trApplyPhysNeed] at hphys; omega
  have hrk_slots : mallocSlotsCost 32 ≤ slotsAvail := by dsimp only [trApplySlotsNeed] at hslots; omega
  ir_alloc_u8(m, physAvail, slotsAvail, exact hrk_phys, exact hrk_slots, newRkBuf, hnewRkNe, hnewRkBd)
  rw [show (BitVec.zeroExtend 64 (32#32 : BitVec 32)).toNat = 32 from rfl] at hnewRkBd ⊢
  ir_sep_apply (tr_forget_rs_tail tr.ratchet padRs htr264 hpadRs4)
  simp only [q_idem, BitVec.add_assoc]
  ir_sep_rw [← hsplit_tr, (split_ptsTo_104 (p := ab 0) (someScBytes_len sc)).symm]
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  ir_sep_rw [loadPairQ_32 (p := trPtr + 0x80#64) hrk32]
  ir_open_inv (rustVec_open m.Block (statePtr + 0x30#64) sd.rootKey)
    as [oldRkCap, oldRkBuf, hrkState24, holdRkLe, holdRk63, holdRkNe, holdRkBd]
  ir_blk protoTripleApply_ir_1
  have htr80_48 : (ptsTo (trPtr + 0x80#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0)) ∗
      ptsTo (trPtr + 0x90#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16)) ∗
      ptsToUninit (trPtr + 0xa0#64) 16) ⊢ |==> ptsToUninit (trPtr + 0x80#64) 48 := by
    have hcat := loadPairQ_32 (p := trPtr + 0x80#64) hrk32
    bv_add_at(hcat)
    rw [← sepConj_assoc, ← hcat]
    exact Entails.trans (sepConj_mono_left _ (ptsTo_to_uninit (p := trPtr + 0x80#64) (n := 32) hrk32))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (ptsToUninit_merge2 (by bv_omega) (by decide))))
  have hb3 := hb3_proto_ok (tailGoal := abiCallPost specC [.i64 trPtr, .i64 statePtr] 0)
    A newRkBuf oldRkBuf sc oldRkCap hab0_bd hab0_mod16 htr264 hrkState24 hnewRkNe hnewRkBd hsc_eq
    hphys hslots hpa_need hsa_need
  ir_drop_vec_buf(m, oldRkCap, oldRkBuf, sd.rootKey, holdRkLe, holdRkBd,
    (physAvail - mallocPhysCost 32), (slotsAvail - mallocSlotsCost 32),
    protoTripleApply_ir_2,
    (simp only [q_idem, BitVec.add_assoc]; ir_sep_rw [(loadPairQ_32 (p := newRkBuf) hrk32).symm]; ir_sep_apply htr80_48),
    (exact IRReaches.conseq (by dsimp only [TrSessionFrame]; sep_cancel) hb3))

end ApplyProto

end BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers
