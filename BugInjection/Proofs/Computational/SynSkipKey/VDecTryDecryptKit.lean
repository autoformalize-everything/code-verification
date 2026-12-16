/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.AllocShims -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge5 -- proof-setup: allow-public-import

/-!
# Shared VDec `try_decrypt_with_state<Coins>` Proof Kit (`Common.VDecTryDecryptKit`)

Shared mutant-independent callee predicates, `CalleeEntryOk` builders, parameterized
alloca-bound lemmas, `IndepReloc` / `RelocAt` combinators, `MkgSplit` / `td_addr_wit`
helpers, and byte-shuffling / struct-packing lemmas shared across `SynSkipKey.Bug08TryDecrypt`,
`SynSkipKey.Bug15TryDecrypt`, and `SynPqxdh.NaturalBug38TryDecrypt`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches StackBelow regsOwn
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_intro sepImp_mp ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add
  ptsTo_va_bound ptsToUninit_va_bound extract_pers bupd_frame_r bupd_mono
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded TargetRef)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageKeys MessageKeyGenerator
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
  rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcDecryptSym aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ChainKeyAt OptSenderChainAt
  ProtoChainKeyData OptProtoChainKeyOwn ProtoMessageKeyData ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  coinsFillSym CoinsPlacement CoinsCodeCtx coinsDraw coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  spqrRecvSym identityKeyIsSameAccountSym privateKeyDerivePubBytesSym chainKeyToPbSym
  ratchetConsumeMessageKeySym ratchetFindRecvChainKeySym sessionStateLocalIkSym
  sessionStateRemoteIkSym sessionStateClearUnackSym rootKeyCreateChainSym publicKeySerializeSym
  growOneProtoChainSym trFromSessionStateSym trApplyToSessionStateSym signalMessageVerifyMacSym
  mkgGenerateKeysSym x25519StaticSecretDropSym
  serializeProtocolAddresses MessageKeyGenValOwn CreateChainResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  identityKeyIsSameAccountSpec signalMessageVerifyMacSpec
  privateKeyDerivePubBytesSpec publicKeySerializeSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  mkgGenerateKeysSpec ratchetConsumeMessageKeySpec ratchetFindRecvChainKeySpec
  chainKeyToPbSpec rootKeyCreateChainSpec rawVecGrowOneSpec x25519Drop32CallSpec
  trFromSessionStateSpec trApplyToSessionStateSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSym protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ofNat64_add_one_ne_zero RelocAt reloc_ptsTo reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  serializeProtocolAddresses_isSome
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (leBytes64_word64_exact)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.MainBridge5 (keyToBytes32_bytesToKey32)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok IRCallSpec SymId)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList CalleeAbiEnv CalleeEntriesOk CalleeEntryOk
  calleeAbiEnv_ofEntries calleeEntriesOk_cons calleeEntryOk_abi calleeEntryOk_abi_sret
)

/-! ## 1. Allocator Spec, Callee Predicates, & `CalleeEntryOk` Builders -/

theorem ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ptsTo_off_bound {p : BitVec 64} {sz off len : Nat}
    (hp : p.toNat + sz ≤ 2 ^ 64) (hpos : 0 < len) (hle : off + len ≤ sz) :
    (p + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

@[expose] def tdAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem td_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap; dsimp only [tdAllocSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hrtPl hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧
        rb.x1.toNat ≤ rb.x0.toNat ∧ mallocPhysCost rb.x0.toNat ≤ pa ∧
        mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans
      (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
      (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ =>
      pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

theorem td_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (req pa sa : Nat) (hrtPl : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa
      m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hrtPl hrt hm)
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

@[expose] def tdMcsBase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

macro "tdAllocPred!(" m:term ")" : term =>
  `(fun s => ∃ req align pa sa,
    s = abiCallSpec 2 1 (tdAllocSpec ($m).Heap ($m).Block req align pa sa ($m).mallocStackNeed))
macro "tdDeallocPred!(" m:term ")" : term =>
  `(fun s => ∃ ptr req pa sa,
    s = abiCallSpec 3 0 (freeBlockNoRefundSpec ($m).Heap ($m).Block ptr req pa sa ($m).freeStackNeed))
macro "tdNoAllocShimPred!" : term => `(fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec)
macro "tdSpqrRecvPred!(" pl:term "," m:term "," F:term "," K:term "," pops:term ")" : term =>
  `(fun s => ∃ stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa,
    s = abiCallSpecSret 2 0 (spqrRecvSpec $F $K ($pops).trPqrValid ($pops).spqrRecvTerminates
      ($m).Heap ($m).Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
      (SpqrOnceStorageInv $pl) (SpqrOnceStorageInv $pl) pa sa
      ($pops).spqrRecvPhys ($pops).spqrRecvSlots ($pops).callStack))
macro "tdSameAccountPred!(" m:term ")" : term =>
  `(fun s => ∃ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB,
    s = abiCallSpec 4 1 (identityKeyIsSameAccountSpec ($m).Block ikAPtr aAPtr ikBPtr aBPtr
      dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB))
macro "tdDerivePubPred!(" pops:term ")" : term =>
  `(fun s => ∃ sretPtr skPtr dq skBs,
    s = abiCallSpecSret 1 0 (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs ($pops).callStack))
macro "tdCkToPbPred!(" m:term ")" : term =>
  `(fun s => ∃ sretPtr ckPtr dq ck pa sa,
    s = abiCallSpecSret 1 0 (chainKeyToPbSpec ($m).Heap ($m).Block sretPtr ckPtr dq ck pa sa
      ($m).mallocStackNeed))
macro "tdConsumeMkPred!(" m:term "," F:term "," pops:term "," abortPre:term ")" : term =>
  `(fun s => ∃ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
    ($pops).allowConsumeMk ∧
    s = abiCallSpecSret 7 0 (ratchetConsumeMessageKeySpec $F ($m).Heap ($m).Block $abortPre
      sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa
      ($pops).consumeMkPhys ($pops).consumeMkSlots ($pops).callStack
      ($pops).consumeMkEval ($pops).consumeMkDom))
macro "tdFindCkPred!(" m:term "," pops:term ")" : term =>
  `(fun s => ∃ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
    s = abiCallSpecSret 2 0 (ratchetFindRecvChainKeySpec ($m).Block sretPtr rsPtr ekPtr
      dqRs dqEk rs ek ($pops).callStack))
macro "tdLocalIkPred!(" m:term "," pops:term ")" : term =>
  `(fun s => ∃ sretPtr selfPtr dq sd,
    s = abiCallSpecSret 1 0 (sessionStateLocalIkSpec ($m).Block sretPtr selfPtr dq sd ($pops).callStack))
macro "tdRemoteIkPred!(" m:term "," pops:term ")" : term =>
  `(fun s => ∃ sretPtr selfPtr dq sd,
    s = abiCallSpecSret 1 0 (sessionStateRemoteIkSpec ($m).Block sretPtr selfPtr dq sd ($pops).callStack))
macro "tdClearUnackPred!(" m:term ")" : term =>
  `(fun s => ∃ selfPtr sd pa sa,
    s = abiCallSpec 1 1 (clearUnackPreKeyMsgSpec ($m).Heap ($m).Block selfPtr sd pa sa ($m).freeStackNeed))
macro "tdCreateChainPred!(" m:term "," pops:term ")" : term =>
  `(fun s => ∃ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
    s = abiCallSpecSret 3 0 (rootKeyCreateChainSpec ($m).Heap ($m).Block ($pops).createChainEval
      sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
      ($pops).callPhys ($pops).callSlots ($pops).callStack))
macro "tdPkSerPred!(" m:term ")" : term =>
  `(fun s => ∃ pkPtr dq pk pa sa, s = abiCallSpec 1 2 (publicKeySerializeSpec $m pkPtr dq pk pa sa))
macro "tdGrowChainPred!(" m:term "," pops:term ")" : term =>
  `(fun s => ∃ hdrPtr oldBuf cap used pa sa, cap ≤ 1000 ∧
    s = abiCallSpec 1 0 (rawVecGrowOneSpec 104 ($m).Heap ($m).Block hdrPtr oldBuf cap used pa sa
      ($pops).callPhys ($pops).callSlots ($pops).callStack))
macro "tdTrFromPred!(" m:term "," pops:term ")" : term =>
  `(fun s => ∃ sretPtr stPtr sd selfS pa sa,
    ((∃ tr, ($pops).trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
    s = abiCallSpecSret 2 0 (trFromSessionStateSpec ($m).Heap ($m).Block ($pops).trExtract
      ($pops).trSessionAfter sretPtr stPtr sd selfS pa sa
      ($pops).callPhys ($pops).callSlots ($pops).callStack))
macro "tdTrApplyPred!(" m:term "," pops:term ")" : term =>
  `(fun s => ∃ trPtr stPtr tr sd pa sa,
    s = abiCallSpec 2 0 (trApplyToSessionStateSpec ($m).Heap ($m).Block trPtr stPtr tr sd pa sa
      ($pops).callPhys ($pops).callSlots ($pops).callStack))
macro "tdVerifyMacPred!(" m:term "," F:term "," pops:term ")" : term =>
  `(fun s => ∃ sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM
      sm smA addrOwn serA sik rik mk pa sa,
    ($pops).allowSignalMsgVerifyMac ∧
    ((serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn ($m).Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn ($m).Block rAddr dqRa rName rDev)) ∧
    s = abiCallSpecSret 7 0 (signalMessageVerifyMacSpec $F ($m).Heap ($m).Block
      sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA
      sik rik mk pa sa ($pops).callPhys ($pops).callSlots ($pops).callStack ($pops).verifyMacEval))
macro "tdMkgGenPred!(" m:term "," F:term "," pops:term ")" : term =>
  `(fun s => ∃ selfPtr pqOptPtr sretPtr v pqKey salt pa sa,
    ($pops).allowSignalMsgVerifyMac ∧
    s = abiCallSpecSret 2 0 (mkgGenerateKeysSpec $F ($m).Heap ($m).Block selfPtr pqOptPtr sretPtr
      v pqKey salt pa sa ($pops).callStack))
macro "tdAesDecPred!(" pl:term "," m:term "," pops:term ")" : term =>
  `(fun s => ∃ sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa,
    s = abiCallSpecSret 6 0 (aes256CbcDecryptSpec $pl ($m).Heap ($m).Block sretPtr ctPtr keyPtr
      ivPtr dqCt dqK dqI ct ckey iv MAX_MALLOC_REQ pa sa
      ($m).mallocStackNeed ($m).freeStackNeed ($pops).callStack))
macro "tdX25519DropPred!(" pops:term ")" : term =>
  `(fun s => ∃ ptr bs, s = abiCallSpec 1 0 (x25519Drop32CallSpec ($pops).callStack ptr bs))
macro "tdAddrFmtPred!(" pl:term "," m:term "," pops:term ")" : term =>
  `(fun s => ∃ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    s = abiCallSpec 2 1 (protocolAddressFmtSpec $pl ($m).Heap ($m).Block addrPtr fmtPtr strPtr
      vtPtr dqAddr nameBytes dev32 pa sa ($pops).callPhys ($pops).callSlots ($pops).callStack))
macro "tdMemcpyPred!" : term => `(fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs))
macro "tdCoinsFillPred!(" pl:term ")" : term =>
  `(fun s => ∃ dqTape dstPtr nextPtr len tape,
    s = abiCallSpec 2 0 (coinsFillUninitSpec $pl dqTape dstPtr nextPtr len tape))
macro "tdCommon20PredsCons!(" pl:term "," m:term "," F:term "," K:term "," pops:term ","
    abortPre:term "," rest:term ")" : term =>
  `(tdAllocPred!($m) :: tdDeallocPred!($m) :: tdNoAllocShimPred! ::
    tdSpqrRecvPred!($pl, $m, $F, $K, $pops) :: tdSameAccountPred!($m) :: tdDerivePubPred!($pops) ::
    tdCkToPbPred!($m) :: tdConsumeMkPred!($m, $F, $pops, $abortPre) :: tdFindCkPred!($m, $pops) ::
    tdLocalIkPred!($m, $pops) :: tdRemoteIkPred!($m, $pops) :: tdClearUnackPred!($m) ::
    tdCreateChainPred!($m, $pops) :: tdPkSerPred!($m) :: tdGrowChainPred!($m, $pops) ::
    tdTrFromPred!($m, $pops) :: tdTrApplyPred!($m, $pops) :: tdVerifyMacPred!($m, $F, $pops) ::
    tdMkgGenPred!($m, $F, $pops) :: tdAesDecPred!($pl, $m, $pops) :: $rest)
macro "tdCommon20Preds!(" pl:term "," m:term "," F:term "," K:term "," pops:term ","
    abortPre:term "," tail:term,* ")" : term =>
  `(tdCommon20PredsCons!($pl, $m, $F, $K, $pops, $abortPre, [$tail,*]))

@[expose] def tdCommon20Sigs : List (TargetRef × Nat × Nat) :=
  [ (.sym VerifiedLibraries.RustStd.rustAllocSym false, 2, 1),
    (.sym VerifiedLibraries.RustStd.rustDeallocSym false, 3, 0),
    (.sym VerifiedLibraries.RustStd.rustNoAllocShimSym false, 0, 0),
    (.sym spqrRecvSym false, 2, 0), (.sym identityKeyIsSameAccountSym false, 4, 1),
    (.sym privateKeyDerivePubBytesSym false, 1, 0), (.sym chainKeyToPbSym false, 1, 0),
    (.sym ratchetConsumeMessageKeySym false, 7, 0), (.sym ratchetFindRecvChainKeySym false, 2, 0),
    (.sym sessionStateLocalIkSym false, 1, 0), (.sym sessionStateRemoteIkSym false, 1, 0),
    (.sym sessionStateClearUnackSym false, 1, 1), (.sym rootKeyCreateChainSym false, 3, 0),
    (.sym publicKeySerializeSym false, 1, 2), (.sym growOneProtoChainSym false, 1, 0),
    (.sym trFromSessionStateSym false, 2, 0), (.sym trApplyToSessionStateSym false, 2, 0),
    (.sym signalMessageVerifyMacSym false, 7, 0), (.sym mkgGenerateKeysSym false, 2, 0),
    (.sym aes256CbcDecryptSym false, 6, 0) ]

@[expose] def tdCommon20Sret : List Bool :=
  [ false, false, false, true, false, true, true, true, true, true,
    true, false, true, false, false, true, false, true, true, true ]

section CalleeEntries

variable {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
  {ctx : SepProp} {mcs : Nat} {symSigs : List (TargetRef × Nat × Nat)}
  {symId : SymId} {sretSyms : List SymId}
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {abortPre : SepProp}
  (hnoVen : ∀ off, pl.veneerAt atom.id off = none)

include hnoVen

section PersistentEntries

variable [SepPersistent ctx]

theorem tdEntry_alloc (hmcs : tdMcsBase m pops ≤ mcs)
    (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsig : symSigs[symId]? = some (.sym VerifiedLibraries.RustStd.rustAllocSym false, 2, 1) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdAllocPred!(m)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨req, align, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [tdAllocSpec, tdMcsBase] at hmcs ⊢; omega,
      td_alloc_ok m req align pa sa hrtPl hrt hm⟩) (hnotSret := hnotSret)

theorem tdEntry_dealloc (hmcs : tdMcsBase m pops ≤ mcs)
    (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsig : symSigs[symId]? = some (.sym VerifiedLibraries.RustStd.rustDeallocSym false, 3, 0) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdDeallocPred!(m)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨ptr, req, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, tdMcsBase] at hmcs ⊢; omega,
      td_dealloc_no_refund_ok m ptr req pa sa hrtPl hrt hm⟩) (hnotSret := hnotSret)

theorem tdEntry_noAllocShim (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsig : symSigs[symId]? = some (.sym VerifiedLibraries.RustStd.rustNoAllocShimSym false, 0, 0) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId tdNoAllocShimPred! sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ hs => ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec]; omega,
      rust_no_alloc_shim_in_runtime_ctx hrtPl hrt⟩) (hnotSret := hnotSret)

section PextEntries

variable (hmcs : tdMcsBase m pops ≤ mcs)
  (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)

include hmcs pext

theorem tdEntry_spqrRecv (hmlkem : pops.allowMlKem)
    (hsig : symSigs[symId]? = some (.sym spqrRecvSym false, 2, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdSpqrRecvPred!(pl, m, F, K, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, i, hs⟩ => ⟨_, hs, {}, by dsimp [spqrRecvSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.spqr_recv_ok hmlkem a b c d e f g h i⟩) (hsret := hsret)

theorem tdEntry_sameAccount
    (hsig : symSigs[symId]? = some (.sym identityKeyIsSameAccountSym false, 4, 1) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdSameAccountPred!(m)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, hs⟩ =>
      ⟨_, hs, {}, by dsimp [identityKeyIsSameAccountSpec, tdMcsBase] at hmcs ⊢; omega,
        pext.identity_key_same_account_ok a b c d e f g h i j k l n o⟩) (hnotSret := hnotSret)

theorem tdEntry_derivePub
    (hsig : symSigs[symId]? = some (.sym privateKeyDerivePubBytesSym false, 1, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdDerivePubPred!(pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, hs⟩ => ⟨_, hs, {}, by dsimp [privateKeyDerivePubBytesSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.private_key_derive_pub_ok a b c d⟩) (hsret := hsret)

theorem tdEntry_ckToPb
    (hsig : symSigs[symId]? = some (.sym chainKeyToPbSym false, 1, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdCkToPbPred!(m)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, hs⟩ => ⟨_, hs, {}, by dsimp [chainKeyToPbSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.chain_key_to_pb_ok a b c d e f⟩) (hsret := hsret)

theorem tdEntry_consumeMk
    (hsig : symSigs[symId]? = some (.sym ratchetConsumeMessageKeySym false, 7, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdConsumeMkPred!(m, F, pops, abortPre)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, hcmk, hs⟩ =>
      ⟨_, hs, {}, by dsimp [ratchetConsumeMessageKeySpec, tdMcsBase] at hmcs ⊢; omega,
        pext.ratchet_consume_mk_ok hcmk a b c d e f g h i j k l n o p q⟩) (hsret := hsret)

theorem tdEntry_findCk
    (hsig : symSigs[symId]? = some (.sym ratchetFindRecvChainKeySym false, 2, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdFindCkPred!(m, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, hs⟩ => ⟨_, hs, {}, by dsimp [ratchetFindRecvChainKeySpec, tdMcsBase] at hmcs ⊢; omega,
      pext.ratchet_find_recv_ck_ok a b c d e f g⟩) (hsret := hsret)

theorem tdEntry_localIk
    (hsig : symSigs[symId]? = some (.sym sessionStateLocalIkSym false, 1, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdLocalIkPred!(m, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, hs⟩ => ⟨_, hs, {}, by dsimp [sessionStateLocalIkSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.session_state_local_ik_ok a b c d⟩) (hsret := hsret)

theorem tdEntry_remoteIk
    (hsig : symSigs[symId]? = some (.sym sessionStateRemoteIkSym false, 1, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdRemoteIkPred!(m, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, hs⟩ => ⟨_, hs, {}, by dsimp [sessionStateRemoteIkSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.session_state_remote_ik_ok a b c d⟩) (hsret := hsret)

theorem tdEntry_clearUnack
    (hsig : symSigs[symId]? = some (.sym sessionStateClearUnackSym false, 1, 1) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdClearUnackPred!(m)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, hs⟩ => ⟨_, hs, {}, by dsimp [clearUnackPreKeyMsgSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.session_state_clear_unack_ok a b c d⟩) (hnotSret := hnotSret)

theorem tdEntry_createChain
    (hsig : symSigs[symId]? = some (.sym rootKeyCreateChainSym false, 3, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdCreateChainPred!(m, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, hs⟩ =>
      ⟨_, hs, {}, by dsimp [rootKeyCreateChainSpec, tdMcsBase] at hmcs ⊢; omega,
        pext.root_key_create_chain_ok a b c d e f g h i j k l⟩) (hsret := hsret)

theorem tdEntry_pkSer
    (hsig : symSigs[symId]? = some (.sym publicKeySerializeSym false, 1, 2) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdPkSerPred!(m)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, hs⟩ => ⟨_, hs, {}, by dsimp [publicKeySerializeSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.public_key_serialize_ok a b c d e⟩) (hnotSret := hnotSret)

theorem tdEntry_growChain
    (hsig : symSigs[symId]? = some (.sym growOneProtoChainSym false, 1, 0) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdGrowChainPred!(m, pops)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, hcap, hs⟩ => ⟨_, hs, {}, by dsimp [rawVecGrowOneSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.grow_one_chain_ok a b c d e f hcap⟩) (hnotSret := hnotSret)

theorem tdEntry_trFrom
    (hsig : symSigs[symId]? = some (.sym trFromSessionStateSym false, 2, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdTrFromPred!(m, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, hrc, hs⟩ => ⟨_, hs, {}, by dsimp [trFromSessionStateSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.tr_from_session_ok a b c d e f hrc⟩) (hsret := hsret)

theorem tdEntry_trApply
    (hsig : symSigs[symId]? = some (.sym trApplyToSessionStateSym false, 2, 0) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdTrApplyPred!(m, pops)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, hs⟩ => ⟨_, hs, {}, by dsimp [trApplyToSessionStateSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.tr_apply_to_session_ok a b c d e f⟩) (hnotSret := hnotSret)

theorem tdEntry_verifyMac
    (hsig : symSigs[symId]? = some (.sym signalMessageVerifyMacSym false, 7, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdVerifyMacPred!(m, F, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, t, u, hvm, ha, hs⟩ =>
      ⟨_, hs, {}, by dsimp [signalMessageVerifyMacSpec, tdMcsBase] at hmcs ⊢; omega,
        pext.signal_msg_verify_mac_ok hvm a b c d e f g h i j k l n o p q r s t u ha⟩) (hsret := hsret)

theorem tdEntry_mkgGen
    (hsig : symSigs[symId]? = some (.sym mkgGenerateKeysSym false, 2, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdMkgGenPred!(m, F, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, hvm, hs⟩ => ⟨_, hs, {}, by dsimp [mkgGenerateKeysSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.mkg_generate_keys_ok hvm a b c d e f g h⟩) (hsret := hsret)

theorem tdEntry_aesDec
    (hsig : symSigs[symId]? = some (.sym aes256CbcDecryptSym false, 6, 0) := by rfl)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdAesDecPred!(pl, m, pops)) sretSyms :=
  calleeEntryOk_abi_sret hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, hs⟩ =>
      ⟨_, hs, {}, by
          dsimp [aes256CbcDecryptSpec, tdMcsBase] at hmcs ⊢
          simp only [Nat.max_def]; split <;> split <;> split <;> omega,
        pext.aes256_cbc_decrypt_ok a b c d e f g h i j k l⟩) (hsret := hsret)

theorem tdEntry_x25519Drop
    (hsig : symSigs[symId]? = some (.sym x25519StaticSecretDropSym false, 1, 0) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdX25519DropPred!(pops)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, hs⟩ => ⟨_, hs, {}, by dsimp [x25519Drop32CallSpec, tdMcsBase] at hmcs ⊢; omega,
      pext.x25519_static_drop_ok a b⟩) (hnotSret := hnotSret)

end PextEntries

end PersistentEntries

theorem tdEntry_addrFmt (hmcs : tdMcsBase m pops ≤ mcs)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hsig : symSigs[symId]? = some (.sym protocolAddressFmtSym false, 2, 1) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdAddrFmtPred!(pl, m, pops)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨a, b, c, d, e, f, g, h, i, hs⟩ => ⟨_, hs, {}, by dsimp [protocolAddressFmtSpec, tdMcsBase] at hmcs ⊢; omega,
      hfmt_ok a b c d e f g h i⟩) (hnotSret := hnotSret)

theorem tdEntry_memcpy (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsig : symSigs[symId]? = some (.sym "memcpy" false, 3, 1) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId tdMemcpyPred! sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨dq, srcBs, hs⟩ => ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; omega,
      AbiCallOk.mono_ctx hcode_mc (memcpy_uninit_sym_ok dq srcBs hsym_mc)⟩) (hnotSret := hnotSret)

theorem tdEntry_coinsFill (hmcs : tdMcsBase m pops ≤ mcs)
    (hcode_coins : ctx ⊢ CoinsCodeCtx pl) (hcoinsPl : CoinsPlacement pl)
    (hsig : symSigs[symId]? = some (.sym coinsFillSym false, 2, 0) := by rfl)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx mcs symSigs symId (tdCoinsFillPred!(pl)) sretSyms :=
  calleeEntryOk_abi hsig (fun r _ _ _ => hnoVen r.offset)
    (fun _ ⟨dqTape, dstPtr, nextPtr, len, tape, hs⟩ =>
      ⟨_, hs, {}, by dsimp [coinsFillUninitSpec, tdMcsBase] at hmcs ⊢; omega,
        AbiCallOk.mono_ctx hcode_coins
          (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape
            hcoinsPl Entails.rfl)⟩) (hnotSret := hnotSret)

theorem tdCommon20CalleeAbiEnv [SepPersistent ctx] {tail : List (IRCallSpec → Prop)}
    (hmcs : tdMcsBase m pops ≤ mcs)
    (hrtPl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (hmlkem : pops.allowMlKem)
    (htail : CalleeEntriesOk onExit atom pl ctx mcs symSigs sretSyms .sysv 20 tail)
    (hsigs : symSigs.take 20 = tdCommon20Sigs := by rfl)
    (hsret : (List.range 20).map sretSyms.contains = tdCommon20Sret := by rfl) :
    CalleeAbiEnv onExit atom pl ctx mcs symSigs
      (calleeEnvOfList pl symSigs (tdCommon20PredsCons!(pl, m, F, K, pops, abortPre, tail))) sretSyms := by
  have hsg : ∀ i (hi : i < 20), symSigs[i]? = tdCommon20Sigs[i]? := fun i hi => by
    rw [← List.getElem?_take_of_lt hi, hsigs]
  have hsr : ∀ i (hi : i < 20), sretSyms.contains i = tdCommon20Sret[i] := fun i hi => by
    have hlen : i < tdCommon20Sret.length := by dsimp [tdCommon20Sret]; omega
    have h1 := congrArg (fun l => l[i]?) hsret
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
      List.getElem?_eq_getElem hlen, Option.some.injEq] at h1
    exact h1
  refine calleeAbiEnv_ofEntries ?_
  refine calleeEntriesOk_cons (tdEntry_alloc hnoVen hmcs hrtPl hrt hm (hsg 0 (by decide)) (hsr 0 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_dealloc hnoVen hmcs hrtPl hrt hm (hsg 1 (by decide)) (hsr 1 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_noAllocShim hnoVen hrtPl hrt (hsg 2 (by decide)) (hsr 2 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_spqrRecv hnoVen hmcs pext hmlkem (hsg 3 (by decide)) (hsr 3 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_sameAccount hnoVen hmcs pext (hsg 4 (by decide)) (hsr 4 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_derivePub hnoVen hmcs pext (hsg 5 (by decide)) (hsr 5 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_ckToPb hnoVen hmcs pext (hsg 6 (by decide)) (hsr 6 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_consumeMk hnoVen hmcs pext (hsg 7 (by decide)) (hsr 7 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_findCk hnoVen hmcs pext (hsg 8 (by decide)) (hsr 8 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_localIk hnoVen hmcs pext (hsg 9 (by decide)) (hsr 9 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_remoteIk hnoVen hmcs pext (hsg 10 (by decide)) (hsr 10 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_clearUnack hnoVen hmcs pext (hsg 11 (by decide)) (hsr 11 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_createChain hnoVen hmcs pext (hsg 12 (by decide)) (hsr 12 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_pkSer hnoVen hmcs pext (hsg 13 (by decide)) (hsr 13 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_growChain hnoVen hmcs pext (hsg 14 (by decide)) (hsr 14 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_trFrom hnoVen hmcs pext (hsg 15 (by decide)) (hsr 15 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_trApply hnoVen hmcs pext (hsg 16 (by decide)) (hsr 16 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_verifyMac hnoVen hmcs pext (hsg 17 (by decide)) (hsr 17 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_mkgGen hnoVen hmcs pext (hsg 18 (by decide)) (hsr 18 (by decide))) ?_
  refine calleeEntriesOk_cons (tdEntry_aesDec hnoVen hmcs pext (hsg 19 (by decide)) (hsr 19 (by decide))) htail

end CalleeEntries

/-! ## 2. Generic Alloca Bounds, `packArgsAux`, `MkgSplit`, & Pure Layout Helpers -/

theorem td_ab0_off_bound {allocas offs : List Nat} {ab : AllocaId → BitVec 64} {sz : Nat}
    (hab : AllocaBaseBoundsMod16Ok allocas offs ab) (h0 : allocas[0]? = some sz)
    {off len : Nat} (hle : off + len ≤ sz) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hb : (ab 0).toNat + sz < 2 ^ 64 := Nat.lt_of_le_of_lt (hab.toBoundsOk 0 sz h0).2 (by decide)
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem td_ab0_off_ne_zero {allocas offs : List Nat} {ab : AllocaId → BitVec 64} {sz : Nat}
    (hab : AllocaBaseBoundsMod16Ok allocas offs ab) (h0 : allocas[0]? = some sz)
    {off : Nat} (hle : off < sz) : ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have hb : (ab 0).toNat + sz < 2 ^ 64 := Nat.lt_of_le_of_lt (hab.toBoundsOk 0 sz h0).2 (by decide)
  have hpos : 0 < (ab 0).toNat := by
    by_contra h
    exact (hab.toBoundsOk 0 sz h0).1
      (BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega))
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)] at hto; omega

theorem td_ab0_align8 {allocas offs : List Nat} {ab : AllocaId → BitVec 64} {sz baseOff : Nat}
    (hab : AllocaBaseBoundsMod16Ok allocas offs ab) (h0 : allocas[0]? = some sz)
    (hoff0 : offs[0]? = some baseOff) {off : Nat}
    (hmod : (baseOff + off) % 8 = 0) (hle : off ≤ sz) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hb : (ab 0).toNat + sz < 2 ^ 64 := Nat.lt_of_le_of_lt (hab.toBoundsOk 0 sz h0).2 (by decide)
  have hm16 : (ab 0).toNat % 16 = baseOff % 16 := hab.toMod16Ok.mod16 (i := 0) (off := baseOff) hoff0
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt hlt]; omega

theorem packArgsAux_eq_some_7 (args : List VDec.IR.Val) (rb : MachineRegs)
    (h : VDec.Lift.packArgsAux {} 0 7 args = some rb) :
    ∃ v0 v1 v2 v3 v4 v5 v6,
      args = [.i64 v0, .i64 v1, .i64 v2, .i64 v3, .i64 v4, .i64 v5, .i64 v6] ∧
      rb.x0 = v0 ∧ rb.x1 = v1 ∧ rb.x2 = v2 ∧ rb.x3 = v3 ∧
      rb.x4 = v4 ∧ rb.x5 = v5 ∧ rb.x6 = v6 := by
  cases args with | nil => simp [VDec.Lift.packArgsAux] at h | cons a0 r0 =>
  cases a0 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r0 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a1 r1 =>
  cases a1 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r1 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a2 r2 =>
  cases a2 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r2 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a3 r3 =>
  cases a3 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r3 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a4 r4 =>
  cases a4 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r4 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a5 r5 =>
  cases a5 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r5 with | nil => simp [VDec.Lift.packArgsAux] at h | cons a6 r6 =>
  cases a6 <;> try simp [VDec.Lift.packArgsAux] at h
  cases r6 with | cons _ _ => simp [VDec.Lift.packArgsAux] at h | nil =>
  rename_i v0 v1 v2 v3 v4 v5 v6
  simp only [VDec.Lift.packArgsAux, Option.some.injEq] at h; subst h
  refine ⟨v0, v1, v2, v3, v4, v5, v6, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [AtomSep.MachineRegs.writeReg64, AtomSep.MachineRegs.writeGpr]

theorem serAddrs_trunc8_eq (sNm rNm : List (BitVec 8)) (sDv rDv : BitVec 32) :
    serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv =
    serializeProtocolAddresses uuidTryParse sNm ((sDv.truncate 8).zeroExtend 32)
      rNm ((rDv.truncate 8).zeroExtend 32) := by
  unfold serializeProtocolAddresses
  rw [show ((sDv.truncate 8).zeroExtend 32).truncate 8 = sDv.truncate 8 by bv_omega,
      show ((rDv.truncate 8).zeroExtend 32).truncate 8 = rDv.truncate 8 by bv_omega]

theorem td_addr_wit {block : BitVec 64 → Nat → SepProp}
    {senderPtr receiverPtr : BitVec 64} {dqS dqR : Dfrac}
    {sName rName : List (BitVec 8)} {sDev rDev : BitVec 32} {sm : SignalMessage}
    (hsnd : (CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse uuidTryParse sName).isSome = true)
    (hrcp : (CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse uuidTryParse rName).isSome = true) :
    let serA := serializeProtocolAddresses uuidTryParse sName sDev rName rDev
    serA ≠ none ∧
    ((serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sN rN sD rD,
        serA = serializeProtocolAddresses uuidTryParse sN sD rN rD ∧
        (ProtocolAddressOwn block senderPtr dqS sName sDev ∗
          ProtocolAddressOwn block receiverPtr dqR rName rDev) =
        (ProtocolAddressOwn block senderPtr dqSa sN sD ∗
          ProtocolAddressOwn block receiverPtr dqRa rN rD)) :=
  ⟨fun hn => by
      have hs := serializeProtocolAddresses_isSome sDev rDev hsnd hrcp
      simp [hn] at hs,
   fun _ => ⟨dqS, dqR, sName, rName, sDev, rDev, rfl, rfl⟩⟩

abbrev SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (pad : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm pad

theorem smUnpacked_to_own (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (pad : List (BitVec 8))
    (h120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hpad : pad.length = 7) :
    SmUnpacked block smPtr dqSm sm smAddrs pad ⊢
      SignalMessageOwn block smPtr dqSm sm smAddrs := by
  dsimp only [SignalMessageOwn, SmUnpacked]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  rw [pure_eq_emp ⟨h120, hpad⟩, emp_sepConj]; exact Entails.rfl

theorem repack_sm_after_aes (block : BitVec 64 → Nat → SepProp) (smPtr ctPtr : BitVec 64)
    (dqSm : Dfrac) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smP7 : List (BitVec 8)) (h120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hP7 : smP7.length = 7) :
    (RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
      ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
      ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
      ptsTo ctPtr dqSm sm.ciphertext ∗
      ((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
        ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
        ptsTo ctPtr dqSm sm.ciphertext) -∗
        RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
      RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
      ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dqSm smP7) ⊢
    SignalMessageOwn block smPtr dqSm sm smAddrs := by
  refine Entails.trans (by sep_perm : _ ⊢
    (((ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
       ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
       ptsTo ctPtr dqSm sm.ciphertext) -∗
       RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext) ∗
     (ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
      ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
      ptsTo ctPtr dqSm sm.ciphertext)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _))
    (Entails.trans (by dsimp only [SmUnpacked]; sep_perm)
      (smUnpacked_to_own block smPtr dqSm sm smAddrs smP7 h120 hP7))

theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

theorem reclaim_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (hl : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← hl]; exact ptsTo_uninit_of_full p bs

theorem reclaim_vec_backing {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full buf bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
      Nat.add_sub_of_le hle]; exact Entails.rfl

theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

theorem trunc8_zext32 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 x) = x := by bv_omega
theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by bv_omega
theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega
theorem zext64_trunc32_trunc8 (w : BitVec 64) :
    (BitVec.zeroExtend 64 (w.truncate 32)).truncate 8 = w.truncate 8 := by bv_omega

theorem zext64_trunc32_bne0_of_eq (resW : BitVec 64) (b : Bool)
    (h : resW = if b then 1#64 else 0#64) :
    ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) = b := by
  rw [h]; cases b <;> decide

theorem add_one_eq_zero_elim {n : Nat} (hn : n < 2 ^ 63)
    (h : (BitVec.ofNat 64 n + 1#64 == 0#64) = true) : False := by
  have hne := ofNat64_add_one_ne_zero hn; simp [beq_iff_eq.mp h] at hne

theorem vecNoneNiche_elim {w0 : BitVec 64} (hne : w0 ≠ vecNoneNicheWord)
    (h : (w0 + 1#64 == 0#64) = true) : False :=
  hne (by have h0 := beq_iff_eq.mp h; dsimp only [vecNoneNicheWord]; bv_omega)

theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  have := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  simpa [List.take_of_length_le (show bs.length ≤ 4 by omega)] using this

theorem ptsTo_eq_u32_of_len4 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 4) :
    ptsTo p .full bs = ptsToU32 p .full (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]; rw [leBytes32_word32_exact h]

theorem word32OfBytesLE_ck_drop12 (ck : ChainKey) :
    word32OfBytesLE (((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index).drop 12) 0 = ck.index := by
  have h32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  rw [List.drop_append_of_le_length (by simp [h32]), List.drop_drop,
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  exact AtomSep.Pure.word32OfBytesLE_leBytes32 ck.index

theorem split_ck_d20_idx (p : BitVec 64) (ck : ChainKey) :
    ptsTo p .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) =
      (ptsTo p .full ((keyToBytes32 ck.key).drop 20) ∗ ptsToU32 (p + 12#64) .full ck.index) := by
  have h32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  dsimp only [ptsToU32]
  rw [ptsTo_append (addr := p) (by simp [h32, leBytes32]),
      show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [h32]]

theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b22) ++ word64OfBytesLE r3 0) >>> 8) =
    word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  all_goals first
    | (congr 1; omega)
    | (simp [show 8 + i - 64 = i - 32 - 8 - 8 - 8 by omega,
         show i - 32 - 8 - 8 - 8 < 64 by omega, show i - 32 - 8 - 8 - 8 < 32 by omega])

theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem bv32_getLsbD_ge (x : BitVec 32) (k : Nat) (hk : 32 ≤ k) : x.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hk))

theorem ptsToU32_pair_eq (p : BitVec 64) (lo hi : BitVec 32) :
    (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) =
      ptsToU64 p .full (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)) := by
  dsimp only [ptsToU32, ptsToU64]
  have hle : leBytes64 (BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
    simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (apply BitVec.eq_of_getLsbD_eq; intro i hi8; simp only [BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, Nat.zero_add,
      hi8, decide_true, Bool.true_and, show i < 64 by omega, show 8 + i < 64 by omega,
      show 16 + i < 64 by omega, show 24 + i < 64 by omega, show 32 + i < 64 by omega,
      show 40 + i < 64 by omega, show 48 + i < 64 by omega, show 56 + i < 64 by omega])
    all_goals solve
      | simp [show i < 32 by omega, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega]
      | (simp [show ¬(32 + i < 32) by omega, show ¬(40 + i < 32) by omega, show ¬(48 + i < 32) by omega,
               show ¬(56 + i < 32) by omega, show 32 + i - 32 = i by omega, show 40 + i - 32 = 8 + i by omega,
               show 48 + i - 32 = 16 + i by omega, show 56 + i - 32 = 24 + i by omega,
               bv32_getLsbD_ge lo (40 + i) (by omega), bv32_getLsbD_ge lo (48 + i) (by omega),
               bv32_getLsbD_ge lo (56 + i) (by omega)]; intro _; omega)
  rw [hle, ptsTo_append (by simp [leBytes32])]; simp [leBytes32]

theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.getD 0 0#8) ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsToU8 (p + 31#64) .full (bs.getD 31 0#8)) := by
  dsimp only [ptsToU8]
  rw [ptsTo_split2 (bs := bs) (n := 1) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 1) (n := 30) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using list_take1_drop bs 0 0#8 (by omega)
  have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop bs 31 0#8 (by omega)
  rw [h0, h31]

theorem and32_0xf8_clamp (b : BitVec 8) :
    (BitVec.zeroExtend 32 b &&& 0xf8#32).truncate 8 = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem bfm32_0_5_clamp (b : BitVec 8) :
    ((Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
        ((BitVec.zeroExtend 32 b).zeroExtend 64) 0 5).truncate 32).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield]

theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
    (ptsToU8 p .full (raw.getD 0 0#8 &&& 0xf8#8) ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30) ∗
      ptsToU8 (p + 31#64) .full ((raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8)) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  dsimp only [ptsToU8]
  rw [← sepConj_assoc, ptsTo_join_step (by simp) (by simp [h32]),
      ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1; apply List.ext_getElem (by simp [h32, (clampScalar ⟨raw, h32⟩).toList_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simp [(clampScalar ⟨raw, h32⟩).toList_length] at hi2; exact hi2
  unfold clampScalar
  simp only [List.Vector.toList_set, List.Vector.get, List.getElem_append, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, h32, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD, h32, List.Vector.set, List.Vector.toList]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD, h32]
    · simp only [show ¬(i < 1) by omega, show i < 0 + 1 + min 30 (32 - 1) by omega, ↓reduceDIte,
        List.getElem_take, List.getElem_drop, show 1 + (i - 1) = i by omega,
        List.Vector.set, List.Vector.toList, List.getElem_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem prevCtr_csinc_eq (idx : BitVec 32) :
    idx - (if Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) then 0#32 else 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · have hf : Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) = false := by
      simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]; bv_omega
    rw [hf, beq_eq_false_iff_ne.mpr hz]; simp

theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

/-! ## 3. Relocation, Exposure, & `IndepReloc` Combinators -/

theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64)
    (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜w0 ≠ vecNoneNicheWord ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗
          TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  dsimp only [VecProtoChainOwn]; simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun cap => sepExists_elim fun bp => ?_
  refine pure_sepConj_elim_left fun ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩ => ?_
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by dsimp only [vecNoneNicheWord]; bv_omega
  let chs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  let hdr16 := leBytes64 bp ++ leBytes64 (BitVec.ofNat 64 chs.length)
  have hr16 := reloc_ptsTo .full hdr16; rw [show hdr16.length = 16 from rfl] at hr16
  have hr_rk := reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  rw [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at hr_rk
  have hr_mfj := reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  rw [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 from rfl] at hr_mfj
  have hr_pc := reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  rw [show (leBytes32 tr.ratchet.previousCounter).length = 4 from rfl] at hr_pc
  have hr_pad := reloc_ptsTo .full pad; rw [hpad] at hr_pad
  have hr256 := reloc_pair hr16
    (reloc_pair
      (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair
            (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only [hdr16] at hr256
  simp only [ptsTo_append (by simp [leBytes64] : (leBytes64 bp).length + (leBytes64 (BitVec.ofNat 64 chs.length)).length ≤ 2 ^ 64),
    show (leBytes64 bp).length = 8 from rfl, BitVec.add_assoc, BitVec.reduceAdd,
    sepConj_assoc, Nat.reduceAdd] at hr256
  let Back := if cap = 0 then emp else
    ProtoChainSliceOwn block bp .full chs ∗
      (if True then
        ptsToUninit (bp + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block bp (104 * cap)
      else emp)
  refine Entails.trans (by dsimp only [IdentityKeyAt, ptsToU64, ptsToU32]; sep_perm :
      _ ⊢ ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ Back ∗ _) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hr256)) ?_
  rw [AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun raw => ?_
  have hp_raw : ∀ (P Q : SepProp),
      (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ Back ∗
        (⌜raw.length = 256⌝ ∗ ptsTo (src + 8#64) .full raw ∗ (P -∗ Q))) =
      (⌜raw.length = 256⌝ ∗
        (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full raw ∗
          (Back ∗ (P -∗ Q)))) := fun _ _ => by sep_perm
  rw [hp_raw]
  refine pure_sepConj_elim_left fun hraw => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine Entails.trans ?_ (sepExists_intro _ raw)
  refine pure_sepConj_intro_left ⟨hw0_ne, hraw⟩
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  have hp_mp : ∀ A B C D : SepProp, ((A ∗ B) ∗ C ∗ D) = (C ∗ A ∗ (B ∗ D)) := fun _ _ _ _ => by sep_perm
  rw [hp_mp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
  refine pure_sepConj_intro_left hdst (Entails.trans ?_ (sepExists_intro _ pad))
  refine pure_sepConj_intro_left ⟨by omega, hpad⟩ (Entails.trans ?_ (sepExists_intro _ cap))
  refine Entails.trans ?_ (sepExists_intro _ bp)
  refine pure_sepConj_intro_left ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩ ?_
  dsimp only [IdentityKeyAt, ptsToU64, ptsToU32]; sep_perm

theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗
        ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own]
    refine sepExists_elim fun t16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hr := reloc_pair (reloc_ptsTo .full (leBytes64 vecNoneNicheWord)) (reloc_ptsTo .full t16)
      src dst (by simp [leBytes64, ht16]; omega)
    dsimp only at hr; rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at hr
    refine Entails.trans (by dsimp only [ptsToU64]; exact Entails.rfl)
      (Entails.trans hr (sepExists_mono fun raw => ?_))
    rw [show 8 + t16.length = 24 by omega]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t16))
    rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; dsimp only [ptsToU64]; exact Entails.rfl
  | some bs => exact reloc_vecU8 block .full bs

theorem expose_box_slice_lt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64,
        ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo ctPtr dq bs ∗
        ((ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
          ptsTo ctPtr dq bs) -∗ RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]
  refine sepExists_elim fun ctPtr => pure_sepConj_elim_left fun ⟨h16, h63, hnz, hbnd⟩ => ?_
  have hct0 : (if bs.length = 0 then emp
      else ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗
        (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
    by_cases h0 : bs.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  rw [hct0]
  have hlt : ptsTo ctPtr dq bs ⊢ ⌜ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dq bs := by
    by_cases h0 : bs = []
    · subst h0; exact pure_sepConj_intro_left (by simpa using ctPtr.isLt) Entails.rfl
    · refine Entails.trans (extract_pers (ptsTo_va_bound h0)) (pure_sepConj_elim_left fun hva => ?_)
      have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo ctPtr dq bs ∗ _)
    (Entails.trans (sepConj_mono_left _ hlt)
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hstrict => ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h63, hnz, hstrict⟩, emp_sepConj]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
    ptsTo ctPtr dq bs ∗ _) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  rw [pure_eq_emp ⟨h16, h63, hnz, hbnd⟩, emp_sepConj, hct0]; sep_perm

theorem aes_out_va_bound {outPtr : BitVec 64} {pt : List (BitVec 8)} {ctLen : Nat}
    (hlt : pt.length < ctLen) (h63 : ctLen < 2 ^ 63) :
    (ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ⊢
    ⌜outPtr.toNat + ctLen ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) := by
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have hpull_r : ∀ (A B : SepProp) (φ : Prop), (A ∗ ⌜φ⌝ ∗ B) = (⌜φ⌝ ∗ A ∗ B) := fun _ _ _ => by sep_perm
  refine Entails.trans (sepConj_mono_right _ (extract_pers (ptsToUninit_va_bound (by omega)))) ?_
  rw [hpull_r]; refine pure_sepConj_elim_left fun hu => ?_
  cases pt with
  | nil =>
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu
    exact pure_sepConj_intro_left (by omega) Entails.rfl
  | cons b bs =>
    refine Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs)))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu; exact pure_sepConj_intro_left (by omega) Entails.rfl

theorem reclaim_messageKeys_84_at (p : BitVec 64) (mks : MessageKeys) :
    (ptsTo p .full (keyToBytes32 mks.cipherKey) ∗
      ptsTo (p + 32#64) .full (keyToBytes32 mks.macKey) ∗
      ptsTo (p + 64#64) .full (blockToBytesLE mks.iv) ∗
      ptsToU32 (p + 80#64) .full mks.counter) ⊢ |==> ptsToUninit p 84 := by
  dsimp only [ptsToU32]
  have hc : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hm : (keyToBytes32 mks.macKey).length = 32 := by simp [keyToBytes32]
  have hi : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
  rw [← sepConj_assoc, ← sepConj_assoc,
      ptsTo_join_step (by rw [hc]) (by simp [hc, hm]),
      ptsTo_join_step (by simp [hc, hm]) (by simp [hc, hm, hi]),
      ptsTo_join_step (by simp [hc, hm, hi]) (by simp [hc, hm, hi, leBytes32])]
  exact reclaim_ptsTo (by simp [hc, hm, hi, leBytes32])

@[expose] def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src; refine Entails.trans ?_ (sepExists_intro _ bs); refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩, emp_sepConj, sepConj_emp]
  exact Entails.rfl

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p)
    (h : IndepReloc P n) : IndepReloc Q n := fun src => by
  rw [← heq src]
  refine Entails.trans (h src)
    (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => heq dst ▸ hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := fun src =>
  pure_sepConj_elim_left fun _ => Entails.trans (h src)
    (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ => by
      dsimp only
      rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp hd, emp_sepConj]; exact hr dst hd⟩,
          emp_sepConj]
      exact Entails.rfl)

private theorem ireloc_frame_r {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp) (h : IndepReloc P n) :
    IndepReloc (fun p => P p ∗ H) n := fun src => by
  refine Entails.trans (sepConj_mono_left H (h src)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
  have hp0 : ∀ (φ : Prop) (A B' : SepProp), ((⌜φ⌝ ∗ A ∗ B') ∗ H) = (⌜φ⌝ ∗ A ∗ (B' ∗ H)) := fun _ _ _ => by sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ (B ∗ H))
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hr dst hd)⟩,
      emp_sepConj]; exact Entails.rfl

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp}
    (h : ∀ x, IndepReloc (F x) n) : IndepReloc (fun p => ∃ₛ x, F x p) n := fun src =>
  sepExists_elim fun x => Entails.trans (h x src)
    (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ => by
      rw [pure_eq_emp ⟨hl, fun dst hd => Entails.trans (hr dst hd) (sepExists_intro (fun y => F y dst) x)⟩,
          emp_sepConj]; exact Entails.rfl)

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := fun src => by
  refine Entails.trans (sepConj_mono_left _ (h1 src))
    (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B1 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun B2 => ?_
  have hp0 : ∀ (φ1 φ2 : Prop) (A1 A2 S1 S2 : SepProp),
      ((⌜φ1⌝ ∗ A1 ∗ S1) ∗ (⌜φ2⌝ ∗ A2 ∗ S2)) = (⌜φ1⌝ ∗ ⌜φ2⌝ ∗ (A1 ∗ A2) ∗ (S1 ∗ S2)) := by intros; sep_perm
  rw [hp0]
  refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := fun p => by
    have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  have hpost_d : ∀ dst : BitVec 64, dst.toNat + (n1 + n2) ≤ 2 ^ 64 →
      (ptsTo dst .full (bs1 ++ bs2) ∗ (B1 ∗ B2) ⊢ P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1)) := fun dst hd => by
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simpa using Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · exact ptsTo_off_bound hd (by omega) (by omega)
    rw [← hsum_eq dst]
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (hr1 dst (by omega))) (sepConj_mono_right _ (hr2 _ hdst2)))
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (B1 ∗ B2))
  rw [hsum_eq src, pure_eq_emp ⟨by simp [hl1, hl2], hpost_d⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_vec24 {φ : Prop} (w0 w1 w2 : BitVec 64) (H : SepProp) :
    IndepReloc (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ H) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hdr : IndepReloc
      (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 :=
    ireloc_congr (fun p => by dsimp only [ptsToU64]; rw [hl, hl]; exact sepConj_assoc _ _ _)
      (ireloc_pair (by simp)
        (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1)))
        (ireloc_ptsTo (leBytes64 w2)))
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hφ⟩ => ?_
  refine Entails.trans (by simp only [sepConj_assoc]; exact Entails.rfl)
    (Entails.trans (ireloc_frame_r H hdr src)
      (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl', hr⟩ => ?_))
  rw [pure_eq_emp ⟨hl', fun dst hd => by
      rw [pure_eq_emp ⟨hd, hφ⟩, emp_sepConj]
      exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc]; exact Entails.rfl)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 :=
  ireloc_exists fun cap => ireloc_exists fun bp =>
    ireloc_vec24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length) _

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 :=
  ireloc_exists fun cap => ireloc_exists fun bp =>
    ireloc_vec24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length) _

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => fun src => ?_
    refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    refine Entails.trans h
      (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ => by
        rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hlen⟩, emp_sepConj]; exact hr dst hd⟩,
            emp_sepConj]; exact Entails.rfl)
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => fun src => ?_
    refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index))
        (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗
          ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗
          ptsTo ((p + 24#64) + 4#64) .full pad) := fun p => by
      rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    rw [heq src]
    refine Entails.trans h32
      (sepExists_mono fun _ => sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨hl, hr⟩ => by
        rw [pure_eq_emp ⟨hl, fun dst hd => by
          rw [pure_eq_emp ⟨hd, hpad⟩, emp_sepConj, heq dst]; exact hr dst hd⟩, emp_sepConj]
        exact Entails.rfl)

private theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 :=
  ireloc_congr (fun _ => by dsimp only [ProtoChainOwn]; simp only [Nat.reduceAdd, sepConj_assoc])
    (ireloc_pure (ireloc_pair (by decide)
      (ireloc_pair (by decide)
        (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey)
          (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
        (ireloc_vecMk block ch.messageKeys))
      (ireloc_optChainKey block ch.chainKey)))

theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩,
        emp_sepConj, ptsTo_nil, emp_sepConj]; exact Entails.rfl
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    exact ireloc_pair (by omega) (ireloc_protoChain block ch) (ih (by omega))

theorem open_protoChainSlice_for_grow (block : BitVec 64 → Nat → SepProp)
    (oldChs : List ProtoChainData) (rcBuf : BitVec 64) (rcCap : Nat)
    (heq : oldChs.length = rcCap) (h104 : 104 * rcCap < 2 ^ 63) :
    (if rcCap = 0 then emp else
      ProtoChainSliceOwn block rcBuf .full oldChs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
        block rcBuf (104 * rcCap)) ⊢
      ∃ₛ (usedBs : List (BitVec 8)) (B : SepProp),
        ⌜usedBs.length = 104 * oldChs.length ∧
          ∀ newBuf : BitVec 64, newBuf.toNat + 104 * oldChs.length ≤ 2 ^ 64 →
            (ptsTo newBuf .full usedBs ∗ B ⊢ ProtoChainSliceOwn block newBuf .full oldChs)⌝ ∗
        (if rcCap = 0 then emp else
          ptsTo rcBuf .full usedBs ∗
            ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length) ∗
            block rcBuf (104 * rcCap)) ∗ B := by
  by_cases hcz : rcCap = 0
  · subst hcz
    have hnil : oldChs = [] := List.eq_nil_of_length_eq_zero heq
    refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨by simp [hnil], fun _ _ => by
          rw [hnil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩,
        emp_sepConj]; simp [sepConj_emp]; exact Entails.rfl
  · simp only [hcz, ↓reduceIte]
    refine Entails.trans (sepConj_mono_left _ (ireloc_protoChainSlice block oldChs (by omega) rcBuf)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun usedBs => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hl, hpack⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ usedBs); refine Entails.trans ?_ (sepExists_intro _ B)
    rw [pure_eq_emp ⟨hl, hpack⟩, emp_sepConj,
        show 104 * (rcCap - oldChs.length) = 104 * rcCap - usedBs.length by omega, ← hl]
    sep_perm

theorem protoChainSlice_append_singleton (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (basePtr : BitVec 64) (ch : ProtoChainData)
    (hlen : 104 * (chs.length + 1) < 2 ^ 64) :
    (ProtoChainSliceOwn block basePtr .full chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) .full ch) ⊢
    ProtoChainSliceOwn block basePtr .full (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil =>
    dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, List.nil_append]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj, sepConj_emp]
    exact Entails.rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.cons_append, ProtoChainSliceOwn] at hlen ⊢
    have haddr : basePtr + BitVec.ofNat 64 (104 * (rest.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, sepConj_assoc]; exact sepConj_mono_right _ (ih (basePtr + 104#64) (by omega))

/-! ## 4. Stage-1..5 Byte-Shuffle & Struct-Pack Lemmas -/

theorem split_ik32_4_3_8_8_8_1 (p : BitVec 64) (lb : List (BitVec 8)) (h32 : lb.length = 32) :
    ptsTo p .full lb =
      (ptsToU32 p .full (word32OfBytesLE (lb.take 4) 0) ∗
        ptsTo (p + 4#64) .full ((lb.drop 4).take 3) ∗
        ptsToU64 (p + 7#64) .full (word64OfBytesLE ((lb.drop 7).take 8) 0) ∗
        ptsToU64 (p + 15#64) .full (word64OfBytesLE ((lb.drop 15).take 8) 0) ∗
        ptsToU64 (p + 23#64) .full (word64OfBytesLE ((lb.drop 23).take 8) 0) ∗
        ptsToU8 (p + 31#64) .full (lb.getD 31 0#8)) := by
  dsimp only [ptsToU32, ptsToU64, ptsToU8]
  rw [leBytes32_word32_exact (by simp [h32]), leBytes64_word64_exact (by simp [h32]),
      leBytes64_word64_exact (by simp [h32]), leBytes64_word64_exact (by simp [h32]),
      ptsTo_split2 (bs := lb) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := lb.drop 4) (n := 3) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := (lb.drop 4).drop 3) (n := 8) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := ((lb.drop 4).drop 3).drop 8) (n := 8) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := (((lb.drop 4).drop 3).drop 8).drop 8) (n := 8) (by simp [h32]) (by simp [h32])]
  have hb31 : lb.drop 31 = [lb.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop lb 31 0#8 (by omega)
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb31]

theorem reassoc_ik32_4_3 (p : BitVec 64) (lb : List (BitVec 8)) (h32 : lb.length = 32) :
    (ptsToU32 p .full (word32OfBytesLE (lb.take 4) 0) ∗
      ptsTo (p + 4#64) .full ((lb.drop 4).take 3)) =
    (ptsTo p .full (lb.take 3) ∗
      ptsToU32 (p + 3#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0)) := by
  dsimp only [ptsToU32]
  rw [leBytes32_word32_exact (by simp [h32]), leBytes32_word32_exact (by simp [h32]),
      ptsTo_join_step (by simp [h32]) (by simp [h32]), ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1
  have h7 : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
    rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by decide), List.drop_take]
  rw [← h7, ← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by decide), List.drop_take]

theorem pack_ik32_3_4_8_8_8_1 (p : BitVec 64) (ik : IdentityKey) (hb : p.toNat + 32 ≤ 2 ^ 64) :
    let lb := ik.publicKey.bytes.toList
    (ptsTo p .full (lb.take 3) ∗
      ptsToU32 (p + 3#64) .full (word32OfBytesLE ((lb.drop 3).take 4) 0) ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE ((lb.drop 7).take 8) 0) ∗
      ptsToU64 (p + 15#64) .full (word64OfBytesLE ((lb.drop 15).take 8) 0) ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE ((lb.drop 23).take 8) 0) ∗
      ptsToU8 (p + 31#64) .full (lb.getD 31 0#8)) ⊢
    IdentityKeyAt p .full ik := by
  dsimp only [IdentityKeyAt, PublicKeyAt]
  set lb := ik.publicKey.bytes.toList
  have h32 : lb.length = 32 := ik.publicKey.bytes.toList_length
  rw [← sepConj_assoc (ptsTo p .full (lb.take 3)), ← reassoc_ik32_4_3 p lb h32,
      sepConj_assoc, ← split_ik32_4_3_8_8_8_1 p lb h32]
  exact pure_sepConj_intro_left hb Entails.rfl

theorem split_ik32_4_2_8_8_1_8_1 (p : BitVec 64) (rb : List (BitVec 8)) (h32 : rb.length = 32) :
    ptsTo p .full rb =
      (ptsToU32 p .full (word32OfBytesLE (rb.take 4) 0) ∗
        ptsToU16 (p + 4#64) .full (word16OfBytesLE ((rb.drop 4).take 2) 0) ∗
        ptsToU64 (p + 6#64) .full (word64OfBytesLE ((rb.drop 6).take 8) 0) ∗
        ptsToU64 (p + 14#64) .full (word64OfBytesLE ((rb.drop 14).take 8) 0) ∗
        ptsToU8 (p + 22#64) .full (rb.getD 22 0#8) ∗
        ptsToU64 (p + 23#64) .full (word64OfBytesLE ((rb.drop 23).take 8) 0) ∗
        ptsToU8 (p + 31#64) .full (rb.getD 31 0#8)) := by
  dsimp only [ptsToU32, ptsToU16, ptsToU64, ptsToU8]
  rw [leBytes32_word32_exact (by simp [h32]), leBytes16_word16_exact (by simp [h32]),
      leBytes64_word64_exact (by simp [h32]), leBytes64_word64_exact (by simp [h32]),
      leBytes64_word64_exact (by simp [h32]),
      ptsTo_split2 (bs := rb) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := rb.drop 4) (n := 2) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := (rb.drop 4).drop 2) (n := 8) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := ((rb.drop 4).drop 2).drop 8) (n := 8) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := (((rb.drop 4).drop 2).drop 8).drop 8) (n := 1) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := ((((rb.drop 4).drop 2).drop 8).drop 8).drop 1) (n := 8) (by simp [h32]) (by simp [h32])]
  have hb22 : (rb.drop 22).take 1 = [rb.getD 22 0#8] := list_take1_drop rb 22 0#8 (by omega)
  have hb31 : rb.drop 31 = [rb.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop rb 31 0#8 (by omega)
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb22, hb31]

theorem reassoc_ik32_8_1 (p : BitVec 64) (r2 r3 : List (BitVec 8))
    (h2 : r2.length = 8) (h3 : r3.length = 8) :
    (ptsToU64 p .full (word64OfBytesLE r2 0) ∗
      ptsToU8 (p + 8#64) .full ((word64OfBytesLE r3 0).truncate 8)) =
    (ptsToU8 p .full (r2.getD 0 0#8) ∗
      ptsToU64 (p + 1#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) := by
  dsimp only [ptsToU64, ptsToU8]
  rw [leBytes64_word64_exact h2, word64_trunc8 h3, leBytes64_word64_exact (by simp [h2])]
  have hr2_eq : r2 = [r2.getD 0 0#8] ++ r2.drop 1 := by
    conv_lhs => rw [← List.take_append_drop 1 r2]
    congr 1; simpa using list_take1_drop r2 0 0#8 (by omega)
  rw [ptsTo_join_step (by rw [h2]) (by simp [h2]),
      show r2 ++ [r3.getD 0 0#8] = [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) by
        rw [← List.append_assoc, ← hr2_eq], ptsTo_append (by simp [h2])]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]

theorem pack_ik32_4_2_1_8_8_8_1 (p : BitVec 64) (ik : IdentityKey) (hb : p.toNat + 32 ≤ 2 ^ 64) :
    let rb := ik.publicKey.bytes.toList
    let r2 := (rb.drop 6).take 8
    let r3 := (rb.drop 14).take 8
    (ptsToU32 p .full (word32OfBytesLE (rb.take 4) 0) ∗
      ptsToU16 (p + 4#64) .full (word16OfBytesLE ((rb.drop 4).take 2) 0) ∗
      ptsToU8 (p + 6#64) .full ((word64OfBytesLE r2 0).truncate 8) ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0) ∗
      ptsToU64 (p + 15#64) .full
        (BitVec.truncate 64
          ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (rb.getD 22 0#8)) ++
            word64OfBytesLE r3 0) >>> 8)) ∗
      ptsToU64 (p + 23#64) .full (word64OfBytesLE ((rb.drop 23).take 8) 0) ∗
      ptsToU8 (p + 31#64) .full (rb.getD 31 0#8)) ⊢
    IdentityKeyAt p .full ik := by
  dsimp only [IdentityKeyAt, PublicKeyAt]
  set rb := ik.publicKey.bytes.toList; have h32 : rb.length = 32 := ik.publicKey.bytes.toList_length
  set r2 := (rb.drop 6).take 8; set r3 := (rb.drop 14).take 8
  have hr2 : r2.length = 8 := by simp [r2, h32]
  have hr3 : r3.length = 8 := by simp [r3, h32]
  have h15_8 : (ptsToU8 (p + 14#64) .full ((word64OfBytesLE r3 0).truncate 8) ∗
      ptsToU64 (p + 15#64) .full (word64OfBytesLE (r3.drop 1 ++ [rb.getD 22 0#8]) 0)) =
      (ptsToU64 (p + 14#64) .full (word64OfBytesLE r3 0) ∗ ptsToU8 (p + 22#64) .full (rb.getD 22 0#8)) := by
    have h := reassoc_ik32_8_1 (p + 14#64) r3 (List.replicate 8 (rb.getD 22 0#8)) hr3 (by simp)
    rw [word64_trunc8 (by simp), show (List.replicate 8 (rb.getD 22 0#8)).getD 0 0#8 = rb.getD 22 0#8 from rfl,
        ← word64_trunc8 hr3] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  rw [word64_trunc8 hr2, extr64_8_bytes hr3, split_ik32_4_2_8_8_1_8_1 p rb h32]
  have h6_8 : (ptsToU8 (p + 6#64) .full (r2.getD 0 0#8) ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) =
      (ptsToU64 (p + 6#64) .full (word64OfBytesLE r2 0) ∗
        ptsToU8 (p + 14#64) .full ((word64OfBytesLE r3 0).truncate 8)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (reassoc_ik32_8_1 (p + 6#64) r2 r3 hr2 hr3).symm
  refine pure_sepConj_intro_left hb (Entails.of_eq ?_)
  calc _ = (ptsToU32 p .full (word32OfBytesLE (rb.take 4) 0) ∗
            ptsToU16 (p + 4#64) .full (word16OfBytesLE ((rb.drop 4).take 2) 0) ∗
            (ptsToU8 (p + 6#64) .full (r2.getD 0 0#8) ∗
              ptsToU64 (p + 7#64) .full (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0)) ∗
            ptsToU64 (p + 15#64) .full (word64OfBytesLE (r3.drop 1 ++ [rb.getD 22 0#8]) 0) ∗
            ptsToU64 (p + 23#64) .full (word64OfBytesLE ((rb.drop 23).take 8) 0) ∗
            ptsToU8 (p + 31#64) .full (rb.getD 31 0#8)) := by simp only [sepConj_assoc]
       _ = (ptsToU32 p .full (word32OfBytesLE (rb.take 4) 0) ∗
            ptsToU16 (p + 4#64) .full (word16OfBytesLE ((rb.drop 4).take 2) 0) ∗
            ptsToU64 (p + 6#64) .full (word64OfBytesLE r2 0) ∗
            (ptsToU8 (p + 14#64) .full ((word64OfBytesLE r3 0).truncate 8) ∗
              ptsToU64 (p + 15#64) .full (word64OfBytesLE (r3.drop 1 ++ [rb.getD 22 0#8]) 0)) ∗
            ptsToU64 (p + 23#64) .full (word64OfBytesLE ((rb.drop 23).take 8) 0) ∗
            ptsToU8 (p + 31#64) .full (rb.getD 31 0#8)) := by rw [h6_8]; simp only [sepConj_assoc]
       _ = _ := by rw [h15_8]; dsimp only [r2, r3]; simp only [sepConj_assoc]

theorem split_ptsTo_256_16x16 (p : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
        ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (p + 96#64) .full ((bs.drop 96).take 16) ∗ ptsTo (p + 112#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 128#64) .full ((bs.drop 128).take 16) ∗ ptsTo (p + 144#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (p + 160#64) .full ((bs.drop 160).take 16) ∗ ptsTo (p + 176#64) .full ((bs.drop 176).take 16) ∗
        ptsTo (p + 192#64) .full ((bs.drop 192).take 16) ∗ ptsTo (p + 208#64) .full ((bs.drop 208).take 16) ∗
        ptsTo (p + 224#64) .full ((bs.drop 224).take 16) ∗ ptsTo (p + 240#64) .full (bs.drop 240)) := by
  have step : ∀ (k : Nat) (q : BitVec 64), k + 16 ≤ 256 →
      ptsTo q .full (bs.drop k) =
        (ptsTo q .full ((bs.drop k).take 16) ∗ ptsTo (q + 16#64) .full (bs.drop (k + 16))) := fun k q hk => by
    rw [ptsTo_split2 (bs := bs.drop k) (n := 16) (by simp [h256]; omega) (by simp [h256]; omega), List.drop_drop]
  rw [show bs = bs.drop 0 from rfl, step 0 p (by decide), step 16 _ (by decide), step 32 _ (by decide),
      step 48 _ (by decide), step 64 _ (by decide), step 80 _ (by decide), step 96 _ (by decide),
      step 112 _ (by decide), step 128 _ (by decide), step 144 _ (by decide), step 160 _ (by decide),
      step 176 _ (by decide), step 192 _ (by decide), step 208 _ (by decide), step 224 _ (by decide)]
  simp only [List.drop_zero, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_36_4_8_4_4_16 (p : BitVec 64) (bs : List (BitVec 8)) (h36 : bs.length = 36) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE (bs.take 4) 0) ∗
        ptsToU64 (p + 4#64) .full (word64OfBytesLE ((bs.drop 4).take 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE ((bs.drop 12).take 4) 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE ((bs.drop 16).take 4) 0) ∗
        ptsTo (p + 20#64) .full (bs.drop 20)) := by
  dsimp only [ptsToU32, ptsToU64]
  rw [leBytes32_word32_exact (by simp [h36]), leBytes64_word64_exact (by simp [h36]),
      leBytes32_word32_exact (by simp [h36]), leBytes32_word32_exact (by simp [h36]),
      ptsTo_split2 (bs := bs) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 4) (n := 8) (by simp [h36]) (by simp [h36]),
      ptsTo_split2 (bs := (bs.drop 4).drop 8) (n := 4) (by simp [h36]) (by simp [h36]),
      ptsTo_split2 (bs := ((bs.drop 4).drop 8).drop 4) (n := 4) (by simp [h36]) (by simp [h36])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ck36_4_8_4_4_16 (p : BitVec 64) (ck : ChainKey) :
    let ckb := keyToBytes32 ck.key
    (ptsTo p .full ckb ∗ ptsToU32 (p + 32#64) .full ck.index) =
      (ptsToU32 p .full (word32OfBytesLE (ckb.take 4) 0) ∗
        ptsToU64 (p + 4#64) .full (word64OfBytesLE ((ckb.drop 4).take 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE ((ckb.drop 12).take 4) 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
        ptsTo (p + 20#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) := by
  set ckb := keyToBytes32 ck.key; have h32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  dsimp only [ptsToU32, ptsToU64]
  rw [leBytes32_word32_exact (by simp [h32]), leBytes64_word64_exact (by simp [h32]),
      leBytes32_word32_exact (by simp [h32]), leBytes32_word32_exact (by simp [h32]),
      ptsTo_split2 (bs := ckb) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := ckb.drop 4) (n := 8) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := (ckb.drop 4).drop 8) (n := 4) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := ((ckb.drop 4).drop 8).drop 4) (n := 4) (by simp [h32]) (by simp [h32]),
      ptsTo_append (addr := p + 20#64) (by simp [h32, leBytes32]),
      show (ckb.drop 20).length = 12 by simp [h32]]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem join_bytes16_4_8_4 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (ptsToU32 p .full (word32OfBytesLE (bs.take 4) 0) ∗
      ptsToU64 (p + 4#64) .full (word64OfBytesLE ((bs.drop 4).take 8) 0) ∗
      ptsToU32 (p + 12#64) .full (word32OfBytesLE ((bs.drop 12).take 4) 0)) =
    ptsTo p .full (bs.take 16) := by
  dsimp only [ptsToU32, ptsToU64]
  rw [leBytes32_word32_exact (by simp [h32]), leBytes64_word64_exact (by simp [h32]),
      leBytes32_word32_exact (by simp [h32]), ← sepConj_assoc,
      ptsTo_join_step (by simp [h32]) (by simp [h32]), ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1
  rw [List.append_assoc, ← List.take_append_drop 4 (bs.take 16), List.take_take,
      Nat.min_eq_left (by omega), List.drop_take,
      ← List.take_append_drop 8 ((bs.drop 4).take 12), List.take_take,
      Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]

theorem split_bytes32_4_8_16_4 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE (bs.take 4) 0) ∗
        ptsToU64 (p + 4#64) .full (word64OfBytesLE ((bs.drop 4).take 8) 0) ∗
        ptsTo (p + 12#64) .full ((bs.drop 12).take 16) ∗
        ptsToU32 (p + 28#64) .full (word32OfBytesLE (bs.drop 28) 0)) := by
  dsimp only [ptsToU32, ptsToU64]
  rw [leBytes32_word32_exact (by simp [h32]), leBytes64_word64_exact (by simp [h32]),
      leBytes32_word32_exact (by simp [h32]),
      ptsTo_split2 (bs := bs) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 4) (n := 8) (by simp [h32]) (by simp [h32]),
      ptsTo_split2 (bs := (bs.drop 4).drop 8) (n := 16) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ck36_16_4_16 (p : BitVec 64) (ck : ChainKey) :
    let ckb := keyToBytes32 ck.key
    (ptsTo p .full ckb ∗ ptsToU32 (p + 32#64) .full ck.index) =
      (ptsTo p .full (ckb.take 16) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
        ptsTo (p + 20#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) := by
  set ckb := keyToBytes32 ck.key; have h32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  dsimp only [ptsToU32]; rw [leBytes32_word32_exact (by simp [h32])]
  rw [ptsTo_split2 (bs := ckb) (n := 16) (by omega) (by omega),
      ptsTo_split2 (bs := ckb.drop 16) (n := 4) (by simp [h32]) (by simp [h32]),
      ptsTo_append (addr := p + 20#64) (by simp [h32, leBytes32]),
      show (ckb.drop 20).length = 12 by simp [h32]]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem pack_ck36_16_4_16 (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
    let ckb := keyToBytes32 ck.key
    (ptsTo p .full (ckb.take 16) ∗
      ptsToU32 (p + 16#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
      ptsTo (p + 20#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) ⊢
    ChainKeyAt p .full ck := by
  dsimp only [ChainKeyAt]; rw [← split_ck36_16_4_16 p ck]; exact pure_sepConj_intro_left hb Entails.rfl

theorem pack_ck36_16_4_12_4 (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
    let ckb := keyToBytes32 ck.key
    (ptsTo p .full (ckb.take 16) ∗
      ptsToU32 (p + 16#64) .full (word32OfBytesLE ((ckb.drop 16).take 4) 0) ∗
      ptsTo (p + 20#64) .full (ckb.drop 20) ∗ ptsToU32 (p + 32#64) .full ck.index) ⊢
    ChainKeyAt p .full ck := by
  set ckb := keyToBytes32 ck.key; have h32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have h16 : (ptsTo (p + 20#64) .full (ckb.drop 20) ∗ ptsToU32 (p + 32#64) .full ck.index) =
      ptsTo (p + 20#64) .full (ckb.drop 20 ++ leBytes32 ck.index) := by
    dsimp only [ptsToU32]; exact ptsTo_join_step (by simp [h32]) (by simp [h32, leBytes32])
  dsimp only; rw [h16]; exact pack_ck36_16_4_16 p ck hb

theorem join_ptsTo_32_16_16 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) = ptsTo p .full bs := by
  rw [ptsTo_join_step (by simp [h32]) (by simp [h32]), List.take_append_drop]

theorem ptsTo_zero32_of_two128 (p : BitVec 64) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128)) =
      ptsTo p .full (List.replicate 32 0#8) := by
  rw [ptsTo_join_step (by rw [show (leBytes128 0#128).length = 16 from rfl]) (by decide)]; rfl

theorem unfold_optSenderChain_some (p : BitVec 64) (sc : SenderChain) :
    OptSenderChainAt p .full (some sc) ⊢
      ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full sc.ratchetKey.publicKey.bytes.toList ∗
      ptsTo (p + 36#64) .full sc.ratchetKey.privateKey.bytes.toList ∗
      ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
      ptsToU32 (p + 100#64) .full sc.chainKey.index := by
  dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
  refine pure_sepConj_elim_left fun _ => sepConj_mono_right _ ?_
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ =>
    Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl))
      (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))))
    (Entails.trans (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem pack_optSenderChain_some_parts (p : BitVec 64) (sc : SenderChain)
    (hb : p.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 p .full 1#32 ∗ PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
      ptsTo (p + 36#64) .full sc.ratchetKey.privateKey.bytes.toList ∗
      ChainKeyAt (p + 68#64) .full sc.chainKey) ⊢ OptSenderChainAt p .full (some sc) := by
  dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine pure_sepConj_intro_left hb (sepConj_mono_right _
    (Entails.trans (by sep_perm : _ ⊢ (_ ∗ _) ∗ _) (sepConj_mono_left _
      (pure_sepConj_intro_left (ptsTo_off_bound hb (by decide) (by decide))
        (sepConj_mono_right _ (pure_sepConj_intro_left (ptsTo_off_bound hb (by decide) (by decide))
          Entails.rfl))))))

theorem pack_optSenderChain_some_raw (p : BitVec 64) (sc : SenderChain)
    (hb : p.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full sc.ratchetKey.publicKey.bytes.toList ∗
      ptsTo (p + 36#64) .full sc.ratchetKey.privateKey.bytes.toList ∗
      ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
      ptsToU32 (p + 100#64) .full sc.chainKey.index) ⊢ OptSenderChainAt p .full (some sc) := by
  have hpk : ptsTo (p + 4#64) .full sc.ratchetKey.publicKey.bytes.toList ⊢
      PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey :=
    pure_sepConj_intro_left (ptsTo_off_bound hb (by decide) (by decide)) Entails.rfl
  have hck : (ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
      ptsToU32 (p + 100#64) .full sc.chainKey.index) ⊢ ChainKeyAt (p + 68#64) .full sc.chainKey := by
    dsimp only [ChainKeyAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left (ptsTo_off_bound hb (by decide) (by decide)) Entails.rfl
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hpk)
    (sepConj_mono_right _ (sepConj_mono_right _ hck)))) (pack_optSenderChain_some_parts p sc hb)

theorem reclaim_optSenderChain_parts (p : BitVec 64) (sc : SenderChain) :
    (ptsToU32 p .full 1#32 ∗ ptsTo (p + 4#64) .full sc.ratchetKey.publicKey.bytes.toList ∗
      ptsTo (p + 36#64) .full sc.ratchetKey.privateKey.bytes.toList ∗
      ptsTo (p + 68#64) .full (keyToBytes32 sc.chainKey.key) ∗
      ptsToU32 (p + 100#64) .full sc.chainKey.index) ⊢ |==> ptsToUninit p 104 := by
  dsimp only [ptsToU32]
  have h1 := sc.ratchetKey.publicKey.bytes.toList_length
  have h2 := sc.ratchetKey.privateKey.bytes.toList_length
  have h3 : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      ptsTo_join_step (by simp [leBytes32]) (by simp [leBytes32, h1]),
      ptsTo_join_step (by simp [leBytes32, h1]) (by simp [leBytes32, h1, h2]),
      ptsTo_join_step (by simp [leBytes32, h1, h2]) (by simp [leBytes32, h1, h2, h3]),
      ptsTo_join_step (by simp [leBytes32, h1, h2, h3]) (by simp [leBytes32, h1, h2, h3, leBytes32])]
  exact reclaim_ptsTo (by simp [leBytes32, h1, h2, h3])

theorem reclaim_chainKeyAt (p : BitVec 64) (ck : ChainKey) :
    ChainKeyAt p .full ck ⊢ |==> ptsToUninit p 36 := by
  dsimp only [ChainKeyAt, ptsToU32]; refine pure_sepConj_elim_left fun _ => ?_
  rw [ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, leBytes32])]
  exact reclaim_ptsTo (by simp [keyToBytes32, leBytes32])

theorem pack_createChainResult_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rk : List (BitVec 8)) (ck : ChainKey) (hb : p.toNat + 72 ≤ 2 ^ 64) (hrk : rk.length = 32) :
    (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full rk ∗ ChainKeyAt (p + 36#64) .full ck) ⊢
      CreateChainResultOwn block p .full (.ok (rk, ck)) :=
  pure_sepConj_intro_left ⟨hb, hrk⟩ Entails.rfl

theorem split_uninit_104_tail (rcBuf' : BitVec 64) (n rcCap' : Nat)
    (hlt : n < rcCap') (hbnd : rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64) :
    ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n)) (104 * (rcCap' - n)) =
      (ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n)) 16 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n) + 16#64) 16 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n) + 32#64) 16 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n) + 48#64) 16 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n) + 64#64) 8 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n) + 72#64) 16 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * n) + 88#64) 16 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * (n + 1))) (104 * (rcCap' - (n + 1)))) := by
  have hrem : 104 * (rcCap' - n) = 104 + 104 * (rcCap' - (n + 1)) := by omega
  have ha104 : rcBuf' + BitVec.ofNat 64 (104 * n) + BitVec.ofNat 64 104 =
      rcBuf' + BitVec.ofNat 64 (104 * (n + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
        ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hrem, ptsToUninit_add (by omega), ha104,
      show (104 : Nat) = 16 + (16 + (16 + (16 + (8 + (16 + 16))))) by decide]
  repeat rw [ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem pack_rustVecU8_opt (block : BitVec 64 → Nat → SepProp) (p ptr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hnz : ptr ≠ 0#64) (hbnd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full ptr ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp else ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ⊢
    RustVecU8Own block p .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ ptr)
  rw [pure_eq_emp ⟨hp24, hle, h63, hnz, hbnd⟩, emp_sepConj]; simp only [↓reduceIte]; sep_perm

theorem pack_rustVecU8_nonempty (block : BitVec 64 → Nat → SepProp) (p ptr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hlt : bs.length < cap) (h63 : cap < 2 ^ 63)
    (hnz : ptr ≠ 0#64) (hbnd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full ptr ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      block ptr cap ∗ ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    RustVecU8Own block p .full bs := by
  have hne : cap ≠ 0 := by omega
  refine Entails.trans ?_ (pack_rustVecU8_opt block p ptr bs cap hp24 (by omega) h63 hnz hbnd)
  simp only [hne, ↓reduceIte]; sep_perm

theorem pack_newRecvChain_proto (block : BitVec 64 → Nat → SepProp)
    (elemPtr newBuf : BitVec 64) (pk : PublicKey) (recvCk : ChainKey)
    (helem : elemPtr.toNat + 104 ≤ 2 ^ 64) (hnb_nz : newBuf ≠ 0#64)
    (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) :
    (ptsToU64 elemPtr .full 33#64 ∗ ptsToU64 (elemPtr + 8#64) .full newBuf ∗
      ptsToU64 (elemPtr + 16#64) .full 33#64 ∗ ptsTo newBuf .full pk.serialize ∗ block newBuf 33 ∗
      ptsToU64 (elemPtr + 24#64) .full 0#64 ∗ ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
      ptsToU64 (elemPtr + 40#64) .full 0#64 ∗ ptsToU64 (elemPtr + 48#64) .full 0#64 ∗
      ptsToU64 (elemPtr + 56#64) .full 8#64 ∗ ptsToU64 (elemPtr + 64#64) .full 0#64 ∗
      OptProtoChainKeyOwn block (elemPtr + 72#64) .full (some (.ofChainKey recvCk))) ⊢
    ProtoChainOwn block elemPtr .full (ProtoChainData.ofReceiverChain ⟨pk, some recvCk, []⟩) := by
  have hser33 : pk.serialize.length = 33 := by unfold PublicKey.serialize; simp [pk.bytes.toList_length]
  dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]
  refine pure_sepConj_intro_left helem ?_
  have hsrk : (ptsToU64 elemPtr .full 33#64 ∗ ptsToU64 (elemPtr + 8#64) .full newBuf ∗
      ptsToU64 (elemPtr + 16#64) .full 33#64 ∗ ptsTo newBuf .full pk.serialize ∗ block newBuf 33) ⊢
      RustVecU8Own block elemPtr .full pk.serialize :=
    Entails.trans (by rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj,
        OfNat.ofNat_ne_zero, ↓reduceIte]; sep_perm)
      (pack_rustVecU8_opt block elemPtr newBuf pk.serialize 33 (by omega) (by omega) (by decide) hnb_nz hnb_bnd)
  have hpriv : (ptsToU64 (elemPtr + 24#64) .full 0#64 ∗ ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
      ptsToU64 (elemPtr + 40#64) .full 0#64) ⊢ RustVecU8Own block (elemPtr + 24#64) .full [] :=
    Entails.trans (by simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
      (pack_rustVecU8_opt block (elemPtr + 24#64) 1#64 [] 0
        (ptsTo_off_bound helem (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide))
  have hmks : (ptsToU64 (elemPtr + 48#64) .full 0#64 ∗ ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
      ptsToU64 (elemPtr + 64#64) .full 0#64) ⊢ VecProtoMessageKeyOwn block (elemPtr + 48#64) .full [] := by
    dsimp only [VecProtoMessageKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    refine pure_sepConj_intro_left ⟨ptsTo_off_bound helem (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide, by decide⟩ ?_
    simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hsrk)
      (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hpriv)
        (sepConj_mono_right _ (sepConj_mono_left _ hmks)))))

theorem pack_vecProtoChain (block : BitVec 64 → Nat → SepProp) (p rcBuf' : BitVec 64)
    (chs : List ProtoChainData) (rcCap' : Nat)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hle : chs.length ≤ rcCap') (hpos : 0 < rcCap')
    (hc63 : rcCap' < 2 ^ 63) (h104 : 104 * rcCap' < 2 ^ 63)
    (hbnz : rcBuf' ≠ 0#64) (hbal : rcBuf'.toNat % 8 = 0)
    (hbbnd : rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 rcCap') ∗ ptsToU64 (p + 8#64) .full rcBuf' ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
      ProtoChainSliceOwn block rcBuf' .full chs ∗
      ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap' - chs.length)) ∗
      block rcBuf' (104 * rcCap')) ⊢ VecProtoChainOwn block p .full chs := by
  dsimp only [VecProtoChainOwn]
  refine Entails.trans ?_ (sepExists_intro _ rcCap'); refine Entails.trans ?_ (sepExists_intro _ rcBuf')
  refine pure_sepConj_intro_left ⟨hp24, hle, hc63, h104, hbnz, hbal, hbbnd⟩ ?_
  have hcne : rcCap' ≠ 0 := by omega
  simp only [hcne, ↓reduceIte]; sep_perm

theorem pack_tripleRatchet_newSc (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (pad4 : List (BitVec 8))
    (hp264 : p.toNat + 264 ≤ 2 ^ 64) (hrk2 : rk2Bs.length = 32) (hpad4 : pad4.length = 4) :
    let npb := newPub.bytes.toList
    let nsb := newPriv.bytes.toList
    let sckb := keyToBytes32 sendCk.key
    (VecProtoChainOwn block p .full (newRcs.map .ofReceiverChain) ∗
      ptsToU32 (p + 24#64) .full 1#32 ∗
      ptsTo (p + 28#64) .full (npb.take 16) ∗ ptsTo (p + 44#64) .full (npb.drop 16) ∗
      ptsTo (p + 60#64) .full (nsb.take 16) ∗ ptsTo (p + 76#64) .full (nsb.drop 16) ∗
      ptsTo (p + 92#64) .full (sckb.take 16) ∗
      ptsToU32 (p + 108#64) .full (word32OfBytesLE ((sckb.drop 16).take 4) 0) ∗
      ptsTo (p + 112#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index) ∗
      ptsTo (p + 128#64) .full rk2Bs ∗
      ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (p + 168#64) .full prevCtr ∗ ptsTo (p + 172#64) .full pad4 ∗
      RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
      IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) ⊢
    TripleRatchetOwn block p .full
      { tr with ratchet :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2Bs
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := newRcs
          previousCounter := prevCtr } } := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  refine pure_sepConj_intro_left hp264 ?_
  simp only [keyToBytes32_bytesToKey32 hrk2]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad4))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, hpad4⟩ Entails.rfl))
  have hpk : (ptsTo (p + 28#64) .full (newPub.bytes.toList.take 16) ∗
      ptsTo (p + 44#64) .full (newPub.bytes.toList.drop 16)) ⊢ PublicKeyAt (p + 28#64) .full newPub := by
    rw [show p + 44#64 = (p + 28#64) + 16#64 by bv_omega,
        join_ptsTo_32_16_16 _ _ newPub.bytes.toList_length]
    exact pure_sepConj_intro_left (ptsTo_off_bound hp264 (by decide) (by decide)) Entails.rfl
  have hsk : (ptsTo (p + 60#64) .full (newPriv.bytes.toList.take 16) ∗
      ptsTo (p + 76#64) .full (newPriv.bytes.toList.drop 16)) =
      ptsTo (p + 60#64) .full newPriv.bytes.toList := by
    rw [show p + 76#64 = (p + 60#64) + 16#64 by bv_omega,
        join_ptsTo_32_16_16 _ _ newPriv.bytes.toList_length]
  have hck := pack_ck36_16_4_16 (p + 92#64) sendCk (ptsTo_off_bound hp264 (by decide) (by decide))
  have hosc := pack_optSenderChain_some_parts (p + 24#64) ⟨⟨newPub, newPriv⟩, sendCk⟩
    (ptsTo_off_bound hp264 (by decide) (by decide))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hck hosc
  have hosc_full := Entails.trans (sepConj_mono_right _
    (Entails.trans (sepConj_mono_left _ hpk) (sepConj_mono_right _
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq hsk)) (sepConj_mono_right _ hck))))) hosc
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hosc_full) (by sep_perm))

theorem split_mkg_tail64 (p : BitVec 64) (seedLen : Nat) (ctr : BitVec 32)
    (tail52 : List (BitVec 8)) (ht52 : tail52.length = 52) :
    (ptsToU64 p .full (BitVec.ofNat 64 seedLen) ∗
      ptsToU32 (p + 8#64) .full ctr ∗ ptsTo (p + 12#64) .full tail52) =
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 seedLen) ++ leBytes32 ctr ++ tail52.take 4) ∗
      ptsTo (p + 16#64) .full ((tail52.drop 4).take 16) ∗
      ptsTo (p + 32#64) .full ((tail52.drop 20).take 16) ∗
      ptsTo (p + 48#64) .full (tail52.drop 36)) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [ptsTo_split2 (bs := tail52) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := tail52.drop 4) (n := 16) (by simp [ht52]) (by simp [ht52]),
      ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16) (by simp [ht52]) (by simp [ht52])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
  rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
      ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]

/-- Bundled split-quad state of a stack-spilled `MessageKeyGenValOwn (.seed mkg)` slot. -/
structure MkgSplit (mkg : MessageKeyGenerator) (p : BitVec 64) where
  cap : Nat
  ptr : BitVec 64
  pad4 : List (BitVec 8)
  tail52 : List (BitVec 8)
  q0 : List (BitVec 8)
  q1 : List (BitVec 8)
  q2 : List (BitVec 8)
  q3 : List (BitVec 8)
  hp4 : pad4.length = 4
  ht52 : tail52.length = 52
  hle : mkg.seed.length ≤ cap
  h63 : cap < 2 ^ 63
  hnz : ptr ≠ 0#64
  hbnd : cap ≠ 0 → ptr.toNat + cap ≤ 2 ^ 64
  hq0 : q0.length = 16
  hq1 : q1.length = 16
  hq2 : q2.length = 16
  hq3 : q3.length = 16
  hp4_eq : ptsTo (p + 4#64) .full pad4 = ptsToU32 (p + 4#64) .full (word32OfBytesLE pad4 0)
  hsp64 :
    (ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (p + 32#64) .full mkg.counter ∗ ptsTo (p + 36#64) .full tail52) =
    (ptsTo (p + 24#64) .full q0 ∗ ptsTo (p + 40#64) .full q1 ∗
      ptsTo (p + 56#64) .full q2 ∗ ptsTo (p + 72#64) .full q3)

theorem pack_mkg_val_seed (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (mkg : MessageKeyGenerator) (ms : MkgSplit mkg p)
    (hal : p.toNat % 8 = 0) (hp88 : p.toNat + 88 ≤ 2 ^ 64) :
    (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full (word32OfBytesLE ms.pad4 0) ∗
      ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 ms.cap) ∗ ptsToU64 (p + 16#64) .full ms.ptr ∗
      ptsTo (p + 24#64) .full ms.q0 ∗ ptsTo (p + 40#64) .full ms.q1 ∗
      ptsTo (p + 56#64) .full ms.q2 ∗ ptsTo (p + 72#64) .full ms.q3 ∗
      (if ms.cap = 0 then emp else ptsTo ms.ptr .full mkg.seed ∗
        ptsToUninit (ms.ptr + BitVec.ofNat 64 mkg.seed.length) (ms.cap - mkg.seed.length) ∗
        block ms.ptr ms.cap)) ⊢
    MessageKeyGenValOwn block p .full (.seed mkg) := by
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (p + 24#64) .full ms.q0 ∗ ptsTo (p + 40#64) .full ms.q1 ∗
     ptsTo (p + 56#64) .full ms.q2 ∗ ptsTo (p + 72#64) .full ms.q3) ∗ _) ?_
  rw [← ms.hsp64, ← ms.hp4_eq]; dsimp only [MessageKeyGenValOwn]
  refine Entails.trans ?_ (sepExists_intro _ ms.pad4)
  refine Entails.trans ?_ (sepExists_intro _ ms.tail52)
  rw [pure_eq_emp ⟨hal, hp88, ms.hp4, ms.ht52⟩, emp_sepConj]
  have hv := pack_rustVecU8_opt block (p + 8#64) ms.ptr mkg.seed ms.cap
    (ptsTo_off_bound hp88 (by decide) (by decide)) ms.hle ms.h63 ms.hnz
    (if hc : ms.cap = 0 then hc ▸ Nat.le_of_lt ms.ptr.isLt else ms.hbnd hc)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
  exact Entails.trans (by sep_perm : _ ⊢ (_ ∗ _ ∗ _ ∗ _) ∗ _)
    (Entails.trans (sepConj_mono_left _ hv) (by sep_perm))

theorem split_vec24_16_8 (p : BitVec 64) (bs : List (BitVec 8)) (h24 : bs.length = 24) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  dsimp only [ptsToU64]
  rw [leBytes64_word64_exact (by simp [h24]), ptsTo_split2 (bs := bs) (n := 16) (by omega) (by omega)]

theorem pack_pollReady_ok (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (pt pt24 pad16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpt24 : pt24.length = 24) (hpad16 : pad16.length = 16) :
    (ptsToU64 sretPtr .full 0xfffffffffffffffe#64 ∗
      (ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own block (sretPtr + 8#64) .full pt) ∗
      ptsTo (sretPtr + 8#64) .full (pt24.take 16) ∗
      ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE (pt24.drop 16) 0) ∗
      ptsTo (sretPtr + 32#64) .full pad16) ⊢
    PollReadyVecResultOwn block sretPtr (some pt) := by
  have hj := (split_vec24_16_8 (sretPtr + 8#64) pt24 hpt24).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj
  dsimp only [PollReadyVecResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad16)
  refine pure_sepConj_intro_left ⟨hsret48, hpad16⟩ ?_
  refine Entails.trans (by rw [← hj]; sep_perm : _ ⊢
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ((ptsTo (sretPtr + 8#64) .full pt24 -∗ RustVecU8Own block (sretPtr + 8#64) .full pt) ∗
      ptsTo (sretPtr + 8#64) .full pt24) ∗ ptsTo (sretPtr + 32#64) .full pad16)
    (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _)))

theorem pack_tripleRatchet_parts (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs : RatchetState) (pqr : List (BitVec 8))
    (hp264 : p.toNat + 264 ≤ 2 ^ 64) :
    (RatchetStateOwn block p .full rs ∗ RustVecU8Own block (p + 176#64) .full pqr ∗
      IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) ⊢
    TripleRatchetOwn block p .full { tr with ratchet := rs, pqrState := pqr } :=
  pure_sepConj_intro_left hp264 Entails.rfl

end BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit
