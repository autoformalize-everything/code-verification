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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `Historical/WeakState` Stage B Part 1a (`WeakStateDecryptPrekey3a`)

Steps `WeakState`'s `message_decrypt_prekey<Coins>` from `+0x15a8` (exit of
`ws_step6b_local_reg_promote`) through `drop_glue<process_prekey_impl>`,
Stage B setup, and the straight-line fresh `SessionStructure::clone` of `bobSd`
into `spF + 0xa90`, stopping at `+0x1c08` right before the first
`try_decrypt_with_state` call.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a

open Arm64 (leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd hiding ptsToU64_pair_eq
open CryptoGames.LibsignalSessionApi
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  handshakeChainCloneAtom messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ProtoChainCloneBounded ofNat64_add_one_ne_zero ofNat64_eq_zero_iff
  reloc_protoChain
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  HandshakeSmallPool ptsToU32_regIds_eq regIdWord
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid MdpPpiEnv exit_mdpSub
  regs_eq_of_fields sepImp_mp_swap simdV10To15Eq_upd
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
)
open LibsignalBinary.Proofs.Cli.SmallClonePool3
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  bug33ChainCloneSpec_frameX16 bug33ChainCloneSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. `HandshakeSmallPool -> bug33ChainCloneSpec` Adapter & Local Macros -/

/-- Adapts any `HandshakeSmallPool` to the direct `m.Heap` `bug33ChainCloneSpec`
interface via `enter`/`exit` around `chain_clone_ok`. -/
theorem ws_chain_clone_of_pool {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
      (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
        m.mallocStackNeed) := by
  rcases hpool with ⟨PoolHeap, hps⟩
  have hok := hps.chain_clone_ok srcBlock sretPtr srcPtr dq ch
    (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS)
  refine AbiCallOk.conseq (spec := amortizedProtoChainCloneSpec PoolHeap m.Block
    srcBlock sretPtr srcPtr dq ch (pa - SMALL_POOL_ENTRY_PHYS)
    (sa - SMALL_POOL_ENTRY_SLOTS) m.mallocStackNeed) (Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [bug33ChainCloneSpec, amortizedProtoChainCloneSpec]
    refine AtomSep.pure_sepConj_elim_left fun h => ?_
    rcases h with ⟨h0, h1, h104, hbd, hpa, hsa⟩
    have hp_eq : pa - SMALL_POOL_ENTRY_PHYS + SMALL_POOL_ENTRY_PHYS = pa := by omega
    have hs_eq : sa - SMALL_POOL_ENTRY_SLOTS + SMALL_POOL_ENTRY_SLOTS = sa := by omega
    have hent := hps.enter (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS)
    rw [hp_eq, hs_eq] at hent
    refine AtomSep.pure_sepConj_intro_left ⟨h0, h1, h104, hbd, by omega, by omega⟩ ?_
    sep_rw [hent]; sep_perm
  · dsimp only [bug33ChainCloneSpec, amortizedProtoChainCloneSpec]
    have hex := hps.exit
      (pa - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys ch)
      (sa - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots ch)
    sep_rw [hex]; sep_perm

private theorem reaches_forget_keyPair {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (kp : CryptoGames.LibsignalSession.KeyPair)
    (h64 : addr.toNat + 64 ≤ 2 ^ 64)
    (hsplit : P ⊢ KeyPairAt addr .full kp ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 0x40 ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_apply_sub (reloc_keyPair .full kp addr addr h64) hsplit ?_
  sym_open_inv as ⟨bs, hbs⟩
  refine reaches_forget_ptsTo_len addr 0x40 hbs (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 2. Live Stack State Between Clone (`+0x1c08`) and First `try_decrypt_with_state` -/

/-- Stack state left live at `+0x1c08` after `ws_stageb_clone_15a8`. -/
def WeakStatePostCloneStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF : BitVec 64) (a : MdpFrontArgs)
    (pm : PreKeySignalMessage) (bobSd : ProtoSessionData) : SepProp :=
  ptsToUninit spF 0x58 ∗
  ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
  ptsToU64 (spF + 0x78#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0x80#64) 0x20 ∗
  ptsToU64 (spF + 0xa0#64) .full a.ctPtr ∗
  ptsToU32 (spF + 0xa8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xac#64) 4 ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
  ptsToUninit (spF + 0xb8#64) 0x18 ∗
  ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
  ptsToUninit (spF + 0xd8#64) 0x2c8 ∗
  ptsToU64 (spF + 0x3a0#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0x3a8#64) 4 ∗
  ptsToU8 (spF + 0x3ac#64) .full 3#8 ∗
  ptsToUninit (spF + 0x3ad#64) 3 ∗
  ptsToU64 (spF + 0x3b0#64) .full (spF + 0x3ac#64) ∗
  ptsToU64 (spF + 0x3b8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3a0#64) ∗
  ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x3d0#64) .full 8#64 ∗
  ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
  ptsToUninit (spF + 0x3e0#64) 0x6b0 ∗
  SessionStructureOwn m.Block (spF + 0xa90#64) .full bobSd ∗
  ptsToUninit (spF + 0xbe8#64) 0x88

/-! ## 3. Framed Tail Helpers (`+0x1858 -> +0x1a18`, `+0x1a18 -> +0x1b10`, `+0x1b10 -> +0x1c08`) -/

private abbrev WsCloneSrc23 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (b2 b3 : BitVec 64)
    (sc : ProtoChainData) (bobSd : ProtoSessionData) : SepProp :=
  ptsToU64 (a.futPtr + 0x118#64) .full b2 ∗
  ptsToU64 (a.futPtr + 0x120#64) .full (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length) ∗
  ptsTo b2 .full bobSd.remoteIdentityPublic ∗
  ptsToU64 (a.futPtr + 0x130#64) .full b3 ∗
  ptsToU64 (a.futPtr + 0x138#64) .full (BitVec.ofNat 64 bobSd.rootKey.length) ∗
  ptsTo b3 .full bobSd.rootKey ∗
  ptsToU64 (a.futPtr + 0x150#64) .full 0#64 ∗
  ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
  ptsToU64 (a.futPtr + 0x1f0#64) .full (-1#64) ∗
  ptsToU32 (a.futPtr + 0x244#64) .full bobSd.previousCounter

private abbrev WsCloneSrc45 (a : MdpFrontArgs) (b4 b5 : BitVec 64)
    (bobSd : ProtoSessionData) : SepProp :=
  ptsToU64 (a.futPtr + 0x160#64) .full b4 ∗
  ptsToU64 (a.futPtr + 0x168#64) .full (BitVec.ofNat 64 bobSd.aliceBaseKey.length) ∗
  ptsTo b4 .full bobSd.aliceBaseKey ∗
  ptsToU64 (a.futPtr + 0x178#64) .full b5 ∗
  ptsToU64 (a.futPtr + 0x180#64) .full (BitVec.ofNat 64 bobSd.pqRatchetState.length) ∗
  ptsTo b5 .full bobSd.pqRatchetState ∗
  ptsToU64 (a.futPtr + 0x220#64) .full (-1#64) ∗
  ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord bobSd)

private abbrev WsPackUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
  ptsToUninit (spF + 0x18#64) 8 ∗ ptsToUninit (spF + 0x20#64) 4 ∗
  ptsToUninit (spF + 0x24#64) 4 ∗ ptsToUninit (spF + 0x28#64) 8

private theorem ws_stageb_clone_1858 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (a : MdpFrontArgs) {rb0 r : MachineRegs} {rem pa1 sa1 : Nat}
    {b2 b3 : BitVec 64} {sc : ProtoChainData} {bobSd : ProtoSessionData}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hrtPl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hspF_al : (rb0.sp - 0xce0#64).toNat % 16 = 0)
    (hsp_lt : (rb0.sp - 0xce0#64).toNat + 0xc70 ≤ 2 ^ 64)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (h2_lo : 1 ≤ bobSd.remoteIdentityPublic.length) (h2_hi : bobSd.remoteIdentityPublic.length ≤ 4096)
    (h3_lo : 1 ≤ bobSd.rootKey.length) (h3_hi : bobSd.rootKey.length ≤ 4096)
    (hb2_bnd : b2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64)
    (hb3_bnd : b3.toNat + bobSd.rootKey.length ≤ 2 ^ 64)
    (hsc_bnd : ProtoChainCloneBounded sc)
    (hpa1 : mallocPhysCost bobSd.remoteIdentityPublic.length + mallocPhysCost bobSd.rootKey.length +
      SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ pa1)
    (hsa1 : mallocSlotsCost bobSd.remoteIdentityPublic.length + mallocSlotsCost bobSd.rootKey.length +
      SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ sa1)
    (hsp : r.sp = rb0.sp - 0xce0#64) (hx19 : r.x19 = a.futPtr)
    (hx26 : r.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (o2 o3 scW : BitVec 64) (scQ1 scQ2 scQ3 scQ4 scQ5 scQ6 : BitVec 128)
      (bsSc : List (BitVec 8)) (rOut : MachineRegs),
      o2 ≠ 0#64 → o2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64 →
      o3 ≠ 0#64 → o3.toNat + bobSd.rootKey.length ≤ 2 ^ 64 →
      (∀ p, ptsTo p .full bsSc =
        (ptsToU64 p .full scW ∗
         ptsToU128 (p + 8#64) .full scQ1 ∗ ptsToU128 (p + 24#64) .full scQ2 ∗
         ptsToU128 (p + 40#64) .full scQ3 ∗ ptsToU128 (p + 56#64) .full scQ4 ∗
         ptsToU128 (p + 72#64) .full scQ5 ∗ ptsToU128 (p + 88#64) .full scQ6)) →
      rOut.sp = rb0.sp - 0xce0#64 → rOut.x19 = a.futPtr → rOut.x20 = scW →
      rOut.x25 = BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) →
      rOut.x28 = 0#64 → rOut.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a18#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToU64 (spF + 0x38#64) .full o3 ∗
         ptsToU32 (spF + 0x44#64) .full bobSd.previousCounter ∗
         ptsTo (spF + 0x48#64) .full
           (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length) ++
            leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
         ptsToU64 (spF + 0x80#64) .full o2 ∗
         ptsToUninit (spF + 0x3e0#64) 0x550 ∗
         ptsTo (spF + 0x930#64) .full (leBytes128 scQ1 ++ leBytes128 scQ2) ∗
         ptsTo (spF + 0x950#64) .full (leBytes128 scQ3 ++ leBytes128 scQ4) ∗
         ptsTo (spF + 0x970#64) .full (leBytes128 scQ5 ++ leBytes128 scQ6) ∗
         WsCloneSrc23 m a b2 b3 sc bobSd ∗
         ptsTo o2 .full bobSd.remoteIdentityPublic ∗ m.Block o2 bobSd.remoteIdentityPublic.length ∗
         ptsTo o3 .full bobSd.rootKey ∗ m.Block o3 bobSd.rootKey.length ∗
         (ptsTo (spF + 0xb20#64) .full bsSc -∗ ProtoChainOwn m.Block (spF + 0xb20#64) .full sc) ∗
         m.Heap (pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length -
             mallocPhysCost bobSd.rootKey.length - SMALL_POOL_ENTRY_PHYS -
             amortizedProtoChainClonePhys sc)
           (sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length -
             mallocSlotsCost bobSd.rootKey.length - SMALL_POOL_ENTRY_SLOTS -
             amortizedProtoChainCloneSlots sc) ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1858#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x44#64) 4 ∗
       ptsToUninit (spF + 0x48#64) 16 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
       ptsToUninit (spF + 0x3e0#64) 0x550 ∗
       ptsToUninit (spF + 0x930#64) 32 ∗ ptsToUninit (spF + 0x950#64) 32 ∗
       ptsToUninit (spF + 0x970#64) 32 ∗
       WsCloneSrc23 m a b2 b3 sc bobSd ∗
       m.Heap pa1 sa1 ∗ Keep) post := by
  dsimp only [WsCloneSrc23]; set spF := rb0.sp - 0xce0#64
  have _ := hspF_al; have _ := hsp_lt; have _ := hfut_lt
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  have hlen2_mod : (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat =
      bobSd.remoteIdentityPublic.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen3_mod : (BitVec.ofNat 64 bobSd.rootKey.length).toNat =
      bobSd.rootKey.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hmc_rem : 0 ≤ rem := Nat.zero_le _
  refine reaches_with_wsMdp wsMdpWin_1858 0x1858 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven1 => ?_
  have _ := hven1 wsMdpWin_1858.id 0x10; have _ := hven1 wsMdpWin_1858.id 0x1c
  have _ := hven1 wsMdpWin_1858.id 0x30; have _ := hven1 wsMdpWin_1858.id 0x4c
  have _ := hven1 wsMdpWin_1858.id 0x58; have _ := hven1 wsMdpWin_1858.id 0x6c
  have _ := hven1 wsMdpWin_1858.id 0x98
  change r.sp = spF at hsp; change r.x26 = spF + 0x370#64 at hx26
  sym_regs
  sym_steps to 0x8; sym_branch hbr_l2z
  · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l2z; omega
  · mdp_clone_vec m rb0 hrtPl hrt hm hrts hmax wsMdpWin_1858 0x1858
      bobSd.remoteIdentityPublic b2 h2_lo hlen2_mod pa1 sa1 (simdV10To15Eq_upd hsimd)
      rA2 ho2_ne ho2_bnd rM2 hsimdM2 hcsS2 hcsA2 hcsM2
    let pa2 := pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length
    let sa2 := sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length
    sym_steps to 0x44; sym_branch hbr_l3z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l3z; omega
    · mdp_clone_vec m rb0 hrtPl hrt hm hrts hmax wsMdpWin_1858 0x1858
        bobSd.rootKey b3 h3_lo hlen3_mod pa2 sa2 hsimdM2
        rA3 ho3_ne ho3_bnd rM3 hsimdM3 hcsS3 hcsA3 hcsM3
      refine reaches_apply_sub
        (mdp_protoChain_peek_word0 (block := m.Block) (p := a.futPtr + 0x188#64) (sc := sc))
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨scW0, hscW0_ne⟩
      sym_steps to 0x90
      · refine reaches_apply_sub
          (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full scW0)
            (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        let pa3a := pa2 - mallocPhysCost bobSd.rootKey.length
        let sa3a := sa2 - mallocSlotsCost bobSd.rootKey.length
        sym_uninit_split spF + 0x3e0#64, [104, 0x4e8]
        sym_steps
        have hch_p : (spF + 0x3e0#64).toNat + 104 ≤ 2 ^ 64 ∧
            ProtoChainCloneBounded sc ∧
            SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ pa3a ∧
            SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ sa3a :=
          ⟨by bv_omega, hsc_bnd, by omega, by omega⟩
        sym_call (liftMdpAtomOk wsMdpWin_1858 0x1858 (by decide)
          (ws_chain_clone_of_pool m hpool m.Block (spF + 0x3e0#64)
            (a.futPtr + 0x188#64) .full sc pa3a sa3a))
        sym_bind_regs rCh; have hcsCh := ‹CalleeSavedPreserved _ _›
        have hsimdCh : SimdV10To15Eq rb0 rCh :=
          simdV10To15Eq_upd (simdV10To15Eq_step hsimdM3 hcsCh)
        refine reaches_apply_sub
          (reloc_protoChain m.Block .full sc (spF + 0x3e0#64)
            (spF + 0xb20#64) (by bv_omega))
          (by sep_frame; exact Entails.rfl) ?_
        sym_open_inv as ⟨bsSc, hbsSc_len⟩
        obtain ⟨scW, scQ1, scQ2, scQ3, scQ4, scQ5, scQ6, hsc_w⟩ :=
          split_ptsTo_104_words hbsSc_len
        have hsc_sp := hsc_w (spF + 0x3e0#64)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_sp
        sep_rw [Entails.of_eq hsc_sp]
        have hx26_ch : rCh.x26 = spF + 0x370#64 := by simp only [rCh]
        rw [regs_eq_of_fields rCh { rCh with x26 := spF + 0x370#64 } (h26 := hx26_ch)]
        sym_steps; sym_bind_regs r1a18
        exit_mdp_to ctx 0x1a18#64
        sep_rw [Entails.of_eq hsc_sp.symm]
        sym_reclaim spF + 0x3e0#64, 0x550
        exact Reaches.mono_pre
          (by dsimp only [WsCloneSrc23, ptsToU64, ptsToU32, pa3a, sa3a, pa2, sa2]; sep_cancel)
          (hk rA2.x0 rA3.x0 scW scQ1 scQ2 scQ3 scQ4 scQ5 scQ6 bsSc r1a18
            ho2_ne ho2_bnd ho3_ne ho3_bnd hsc_w rfl rfl rfl rfl rfl rfl
            (simdV10To15Eq_upd hsimdCh))

private theorem ws_stageb_clone_1a18 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 r : MachineRegs} {rem pa3 sa3 : Nat} {b4 b5 : BitVec 64}
    {bobSd : ProtoSessionData} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hrtPl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hspF_al : (rb0.sp - 0xce0#64).toNat % 16 = 0)
    (hsp_lt : (rb0.sp - 0xce0#64).toNat + 0xc70 ≤ 2 ^ 64)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hrem : m.mallocStackNeed ≤ rem)
    (h4_lo : 1 ≤ bobSd.aliceBaseKey.length) (h4_hi : bobSd.aliceBaseKey.length ≤ 4096)
    (h5_lo : 1 ≤ bobSd.pqRatchetState.length) (h5_hi : bobSd.pqRatchetState.length ≤ 262144)
    (hb4_bnd : b4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64)
    (hb5_bnd : b5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64)
    (hpa3 : mallocPhysCost bobSd.aliceBaseKey.length +
      mallocPhysCost bobSd.pqRatchetState.length ≤ pa3)
    (hsa3 : mallocSlotsCost bobSd.aliceBaseKey.length +
      mallocSlotsCost bobSd.pqRatchetState.length ≤ sa3)
    (hsp : r.sp = rb0.sp - 0xce0#64) (hx19 : r.x19 = a.futPtr)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (o4 o5 : BitVec 64) (rOut : MachineRegs),
      o4 ≠ 0#64 → o4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64 →
      o5 ≠ 0#64 → o5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64 →
      rOut.sp = rb0.sp - 0xce0#64 → rOut.x9 = (rb0.sp - 0xce0#64) + 0x930#64 →
      rOut.x19 = a.futPtr → rOut.x20 = -1#64 → rOut.x21 = o5 → rOut.x22 = -1#64 →
      rOut.x23 = o4 → rOut.x24 = BitVec.ofNat 64 bobSd.aliceBaseKey.length →
      rOut.x25 = r.x25 → rOut.x26 = BitVec.ofNat 64 bobSd.pqRatchetState.length →
      rOut.x27 = (rb0.sp - 0xce0#64) + 0x210#64 → rOut.x28 = r.x28 →
      rOut.x29 = rb0.sp - 0x60#64 → rOut.simd.v8.truncate 64 = regIdWord bobSd →
      SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b10#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToU64 (spF + 0x30#64) .full r.x20 ∗
         WsCloneSrc45 a b4 b5 bobSd ∗
         ptsTo o4 .full bobSd.aliceBaseKey ∗ m.Block o4 bobSd.aliceBaseKey.length ∗
         ptsTo o5 .full bobSd.pqRatchetState ∗ m.Block o5 bobSd.pqRatchetState.length ∗
         m.Heap (pa3 - mallocPhysCost bobSd.aliceBaseKey.length - mallocPhysCost bobSd.pqRatchetState.length)
           (sa3 - mallocSlotsCost bobSd.aliceBaseKey.length - mallocSlotsCost bobSd.pqRatchetState.length) ∗
         Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a18#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToUninit (spF + 0x30#64) 8 ∗
       WsCloneSrc45 a b4 b5 bobSd ∗
       m.Heap pa3 sa3 ∗ Keep) post := by
  dsimp only [WsCloneSrc45]; set spF := rb0.sp - 0xce0#64
  have _ := hspF_al; have _ := hsp_lt; have _ := hfut_lt
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  have hlen4_mod : (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat =
      bobSd.aliceBaseKey.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen5_mod : (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat =
      bobSd.pqRatchetState.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hmc_rem : 0 ≤ rem := Nat.zero_le _
  refine reaches_with_wsMdp wsMdpWin_19d4 0x19d4 0x44 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven2 => ?_
  have _ := hven2 wsMdpWin_19d4.id 0xc8; have _ := hven2 wsMdpWin_19d4.id 0xd4
  have _ := hven2 wsMdpWin_19d4.id 0xec; have _ := hven2 wsMdpWin_19d4.id 0x108
  have _ := hven2 wsMdpWin_19d4.id 0x114; have _ := hven2 wsMdpWin_19d4.id 0x128
  sym_regs
  sym_steps to 0xc0; sym_branch hbr_l4z
  · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l4z; omega
  · mdp_clone_vec m rb0 hrtPl hrt hm hrts hmax wsMdpWin_19d4 0x19d4
      bobSd.aliceBaseKey b4 h4_lo hlen4_mod pa3 sa3 (simdV10To15Eq_upd hsimd)
      rA4 ho4_ne ho4_bnd rM4 hsimdM4 hcsS4 hcsA4 hcsM4
    let pa4 := pa3 - mallocPhysCost bobSd.aliceBaseKey.length
    let sa4 := sa3 - mallocSlotsCost bobSd.aliceBaseKey.length
    sym_steps to 0x100; sym_branch hbr_l5z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l5z; omega
    · mdp_clone_vec m rb0 hrtPl hrt hm hrts hmax wsMdpWin_19d4 0x19d4
        bobSd.pqRatchetState b5 h5_lo hlen5_mod pa4 sa4 hsimdM4
        rA5 ho5_ne ho5_bnd rM5 hsimdM5 hcsS5 hcsA5 hcsM5
      sym_steps; sym_bind_regs r1b10
      exit_mdp_to ctx 0x1b10#64
      have hd8_eq : r1b10.simd.v8.truncate 64 = regIdWord bobSd := by
        dsimp only [r1b10]
        rw [hcsM5.d8_eq, hcsA5.d8_eq, hcsS5.d8_eq, hcsM4.d8_eq, hcsA4.d8_eq, hcsS4.d8_eq]
        simp
      exact Reaches.mono_pre (by dsimp only [WsCloneSrc45, ptsToU64, pa4, sa4]; sep_cancel)
        (hk rA4.x0 rA5.x0 r1b10 ho4_ne ho4_bnd ho5_ne ho5_bnd
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8_eq
          (simdV10To15Eq_upd hsimdM5))

private theorem ws_stageb_pack_1b10 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 r : MachineRegs} {rem : Nat}
    {o1 o2 o3 o4 o5 scW : BitVec 64} {scQ1 scQ2 scQ3 scQ4 scQ5 scQ6 : BitVec 128}
    {bsSc : List (BitVec 8)} {sc : ProtoChainData} {pm : PreKeySignalMessage}
    {bobSd : ProtoSessionData} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hspF_al : (rb0.sp - 0xce0#64).toNat % 16 = 0)
    (hsp_lt : (rb0.sp - 0xce0#64).toNat + 0xc70 ≤ 2 ^ 64)
    (hsc_s : bobSd.senderChain = some sc) (hrc_n : bobSd.receiverChains = [])
    (hppk_n : bobSd.pendingPreKey = none) (hpkp_n : bobSd.pendingKyberPreKey = none)
    (h1_lo : 1 ≤ bobSd.localIdentityPublic.length) (h1_hi : bobSd.localIdentityPublic.length ≤ 4096)
    (h2_lo : 1 ≤ bobSd.remoteIdentityPublic.length) (h2_hi : bobSd.remoteIdentityPublic.length ≤ 4096)
    (h3_lo : 1 ≤ bobSd.rootKey.length) (h3_hi : bobSd.rootKey.length ≤ 4096)
    (h4_lo : 1 ≤ bobSd.aliceBaseKey.length) (h4_hi : bobSd.aliceBaseKey.length ≤ 4096)
    (h5_lo : 1 ≤ bobSd.pqRatchetState.length) (h5_hi : bobSd.pqRatchetState.length ≤ 262144)
    (hver_eq : (if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (ho1_ne : o1 ≠ 0#64) (ho1_bnd : o1.toNat + bobSd.localIdentityPublic.length ≤ 2 ^ 64)
    (ho2_ne : o2 ≠ 0#64) (ho2_bnd : o2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64)
    (ho3_ne : o3 ≠ 0#64) (ho3_bnd : o3.toNat + bobSd.rootKey.length ≤ 2 ^ 64)
    (ho4_ne : o4 ≠ 0#64) (ho4_bnd : o4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64)
    (ho5_ne : o5 ≠ 0#64) (ho5_bnd : o5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64)
    (hsc_w : ∀ p, ptsTo p .full bsSc =
      (ptsToU64 p .full scW ∗
       ptsToU128 (p + 8#64) .full scQ1 ∗ ptsToU128 (p + 24#64) .full scQ2 ∗
       ptsToU128 (p + 40#64) .full scQ3 ∗ ptsToU128 (p + 56#64) .full scQ4 ∗
       ptsToU128 (p + 72#64) .full scQ5 ∗ ptsToU128 (p + 88#64) .full scQ6))
    (hsp : r.sp = rb0.sp - 0xce0#64) (hx9 : r.x9 = (rb0.sp - 0xce0#64) + 0x930#64)
    (hx19 : r.x19 = a.futPtr) (hx20 : r.x20 = -1#64) (hx21 : r.x21 = o5)
    (hx22 : r.x22 = -1#64) (hx23 : r.x23 = o4)
    (hx24 : r.x24 = BitVec.ofNat 64 bobSd.aliceBaseKey.length)
    (hx25 : r.x25 = 8#64) (hx26 : r.x26 = BitVec.ofNat 64 bobSd.pqRatchetState.length)
    (hx27 : r.x27 = (rb0.sp - 0xce0#64) + 0x210#64) (hx28 : r.x28 = 0#64)
    (hx29 : r.x29 = rb0.sp - 0x60#64) (hd8 : r.simd.v8.truncate 64 = regIdWord bobSd)
    (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (rC : MachineRegs),
      rC.sp = rb0.sp - 0xce0#64 → rC.x19 = a.futPtr →
      rC.x27 = (rb0.sp - 0xce0#64) + 0x210#64 → rC.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rC →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1c08#64)
        (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ WsPackUninit spF ∗
         ptsToUninit (spF + 0x30#64) 16 ∗ ptsToUninit (spF + 0x44#64) 4 ∗
         ptsToUninit (spF + 0x48#64) 16 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
         ptsToUninit (spF + 0x90#64) 8 ∗
         ptsToU32 (spF + 0xa8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
         ptsToUninit (spF + 0xb8#64) 8 ∗ ptsToUninit (spF + 0xc0#64) 4 ∗
         ptsToUninit (spF + 0x930#64) 96 ∗
         SessionStructureOwn m.Block (spF + 0xa90#64) .full bobSd ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b10#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ WsPackUninit spF ∗
       ptsToU64 (spF + 0x30#64) .full scW ∗ ptsToU64 (spF + 0x38#64) .full o3 ∗
       ptsToU32 (spF + 0x44#64) .full bobSd.previousCounter ∗
       ptsTo (spF + 0x48#64) .full
         (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length) ++
          leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
       ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToU64 (spF + 0x90#64) .full o1 ∗
       ptsToU32 (spF + 0xa8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
       ptsToU64 (spF + 0xb8#64) .full (BitVec.ofNat 64 bobSd.localIdentityPublic.length) ∗
       ptsToU32 (spF + 0xc0#64) .full bobSd.sessionVersion ∗
       ptsTo (spF + 0x930#64) .full (leBytes128 scQ1 ++ leBytes128 scQ2) ∗
       ptsTo (spF + 0x950#64) .full (leBytes128 scQ3 ++ leBytes128 scQ4) ∗
       ptsTo (spF + 0x970#64) .full (leBytes128 scQ5 ++ leBytes128 scQ6) ∗
       ptsToUninit (spF + 0xa90#64) 344 ∗
       ptsTo o1 .full bobSd.localIdentityPublic ∗ m.Block o1 bobSd.localIdentityPublic.length ∗
       ptsTo o2 .full bobSd.remoteIdentityPublic ∗ m.Block o2 bobSd.remoteIdentityPublic.length ∗
       ptsTo o3 .full bobSd.rootKey ∗ m.Block o3 bobSd.rootKey.length ∗
       ptsTo o4 .full bobSd.aliceBaseKey ∗ m.Block o4 bobSd.aliceBaseKey.length ∗
       ptsTo o5 .full bobSd.pqRatchetState ∗ m.Block o5 bobSd.pqRatchetState.length ∗
       (ptsTo (spF + 0xb20#64) .full bsSc -∗ ProtoChainOwn m.Block (spF + 0xb20#64) .full sc) ∗
       Keep) post := by
  dsimp only [WsPackUninit]; set spF := rb0.sp - 0xce0#64
  have _ := hspF_al; have _ := hsp_lt
  sym_uninit_split spF + 0xa90#64,
    List.replicate 19 8 ++ List.replicate 6 16 ++
    [8, 8, 8, 4, 4, 8, 4, 4, 8, 8, 8, 4, 4, 4, 4, 8]
  refine reaches_materialize_uninit (spF + 8#64) 8 (by sep_frame; exact Entails.rfl) fun u08 hu08 => ?_
  refine reaches_materialize_uninit (spF + 0x10#64) 8 (by sep_frame; exact Entails.rfl) fun u10 hu10 => ?_
  refine reaches_materialize_uninit (spF + 0x18#64) 8 (by sep_frame; exact Entails.rfl) fun u18 hu18 => ?_
  refine reaches_materialize_uninit (spF + 0x20#64) 4 (by sep_frame; exact Entails.rfl) fun u20 hu20 => ?_
  refine reaches_materialize_uninit (spF + 0x24#64) 4 (by sep_frame; exact Entails.rfl) fun u24 hu24 => ?_
  refine reaches_materialize_uninit (spF + 0x28#64) 8 (by sep_frame; exact Entails.rfl) fun u28 hu28 => ?_
  refine reaches_materialize_uninit (spF + 0xbb4#64) 4 (by sep_frame; exact Entails.rfl) fun pPpk huPpk => ?_
  refine reaches_materialize_uninit (spF + 0xbd4#64) 4 (by sep_frame; exact Entails.rfl) fun pPkp huPkp => ?_
  have hp30 := ptsToU64_pair_eq (spF + 0x30#64) scW o3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp30
  sep_rw [Entails.of_eq hp30]
  refine reaches_with_wsMdp wsMdpWin_1b10 0x1b10 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps to 0xf4; sym_branch hver_ne
  · exact False.elim (ver_check_contra bobSd.sessionVersion
      pm.message.messageVersion hver_eq hver_ne)
  · sym_bind_regs rC
    exit_mdp_to ctx 0x1c08#64
    have hsc_out := (hsc_w (spF + 0xb20#64)).symm
    dsimp only [ptsToU64, ptsToU128] at hsc_out
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_out
    have hpack_clone := mdp_pack_cloned_ss (block := m.Block) (p := spF + 0xa90#64)
      (o1 := o1) (o2 := o2) (o3 := o3) (o4 := o4) (o5 := o5)
      (wPpk8 := word64OfBytesLE u18 0) (wPpk24 := word32OfBytesLE u28 0)
      (wPpk28 := word32OfBytesLE u28 4) (wPpk32 := word64OfBytesLE u10 0)
      (wPpk40 := word32OfBytesLE u24 0) (wPkp8 := word64OfBytesLE u08 0)
      (wPkp24 := word32OfBytesLE u20 0) (bsSc := bsSc) (pPpk := pPpk) (pPkp := pPkp)
      (by bv_omega) hsc_s hrc_n hppk_n hpkp_n
      h1_lo (by omega) h2_lo (by omega) h3_lo (by omega) h4_lo (by omega) h5_lo (by omega)
      ho1_ne ho1_bnd ho2_ne ho2_bnd ho3_ne ho3_bnd ho4_ne ho4_bnd ho5_ne ho5_bnd huPpk huPkp
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_clone
    rw [hd8]; sep_rw [Entails.of_eq hsc_out]
    refine reaches_apply_sub hpack_clone (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 8#64) 8 hu08 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x10#64) 8 hu10 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x18#64) 8 hu18 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x20#64) 4 hu20 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x24#64) 4 hu24 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 0x28#64) 8 hu28 (by sep_frame; exact Entails.rfl) ?_
    sym_reclaim spF + 0x30#64, 16
    sym_reclaim spF + 0x44#64, 4
    sym_reclaim spF + 0x48#64, 16
    sym_reclaim spF + 0x80#64, 8
    sym_reclaim spF + 0x90#64, 8
    sym_reclaim spF + 0xb8#64, 8
    sym_reclaim spF + 0xc0#64, 4
    sym_reclaim spF + 0x930#64, 96
    exact Reaches.mono_pre (by dsimp only [WsPackUninit, ptsToU32]; sep_cancel)
      (hk rC rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))

/-! ## 4. Stage B Part 1a: `drop_glue<ppi>` + Fresh Bob `SessionStructure::clone` (`+0x15a8 -> +0x1c08`) -/

theorem ws_stageb_clone_15a8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (a : MdpFrontArgs)
    {rb0 rB : MachineRegs} {rem paB saB : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : CryptoGames.LibsignalSession.KeyPair}
    {prev : List (List (BitVec 8))} {bobSd : ProtoSessionData}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hpaB : 10000000 ≤ paB) (hsaB : 640 ≤ saB)
    (hfresh : Bug33FreshBobSd bobSd pm.message.messageVersion)
    (hspB : rB.sp = rb0.sp - 0xce0#64) (hx10 : rB.x10 = resultOkNeg2Word)
    (hx19 : rB.x19 = a.futPtr) (hx21 : rB.x21 = 0#64) (hx23 : rB.x23 = 0#64)
    (hx24 : rB.x24 = kp.preKeyId.zeroExtend 64) (hx25 : rB.x25 = 0#64)
    (hx26 : rB.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx28 : rB.x28 = a.cxPtr) (hx29 : rB.x29 = rb0.sp - 0x60#64)
    (hsimdB : SimdV10To15Eq rb0 rB)
    (hk : ∀ (opkWord : BitVec 64) paC saC (rC : MachineRegs),
      opkWord.truncate 32 = 0#32 →
      paB - 10000000 ≤ paC → saB - 640 ≤ saC →
      rC.sp = rb0.sp - 0xce0#64 → rC.x19 = a.futPtr →
      rC.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      rC.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rC →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1c08#64)
        (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
         ptsToU64 (a.futPtr + 0x298#64) .full opkWord ∗
         ptsToU64 (a.futPtr + 0x2a0#64) .full
           (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
         ptsToU32 (a.futPtr + 0x2a8#64) .full pm.signedPreKeyId ∗
         ptsToUninit (a.futPtr + 0x2ac#64) 0x52c ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         WeakStatePostCloneStack m spF a pm bobSd ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paC saC ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15a8#64)
      (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗
       WsStageAOuter m a rb0 prev (some bobSd) ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToUninit spF 0x90 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xb8#64) .full (pm.signedPreKeyId.zeroExtend 64) ∗
       ptsToU64 (spF + 0xc0#64) .full 1#64 ∗
       ptsToUninit (spF + 0xc8#64) 8 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗ m.Heap paB saB ∗ Keep) post := by
  dsimp only [WsStageAOuter]; set spF := rb0.sp - 0xce0#64
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  rcases hfresh with ⟨⟨sc, hsc_s, hsc1, hsc2, hsc3, hsc4⟩, hrc_n, hppk_n, hpkp_n,
    h1_lo, h1_hi, h2_lo, h2_hi, h3_lo, h3_hi, h4_lo, h4_hi, h5_lo, h5_hi, hver_eq⟩
  have ⟨hsc_bnd, hsc_p, hsc_s_cost⟩ := mdp_chain_clone_budget sc hsc1 hsc2 hsc3 hsc4
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have ⟨hbudP, hbudS⟩ := mdp_vec_clone_budget
    bobSd.localIdentityPublic.length bobSd.remoteIdentityPublic.length
    bobSd.rootKey.length bobSd.aliceBaseKey.length bobSd.pqRatchetState.length
    h1_hi h2_hi h3_hi h4_hi h5_hi
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  sym_uninit_split spF, [8, 8, 8, 8, 4, 4, 8, 8, 8, 4, 4, 16, 8, 8, 8, 16, 8, 8]
  sym_uninit_split spF + 0xd8#64,
    [0x2c8, 8, 4, 1, 3, 8, 8, 8, 8, 8, 8, 0x550, 32, 32, 32, 0x100, 344, 0x88]
  sym_uninit_split a.futPtr + 0x250#64, [8, 8, 8, 4, 4, 8, 8, 0x18, 16, 4, 0x14]
  dsimp only [MdpPpiEnv, SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨hrec_bnd, hss_bnd⟩
  rw [hsc_s, hrc_n, hppk_n, hpkp_n]
  dsimp only [RustVecU8Own, VecProtoChainOwn, OptProtoChainOwn,
    OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨c1, b1, c2, b2, c3, b3, cRc, bRc, c4, b4, c5, b5,
    ppkT40, pkpT24,
    hb1_h, h1_le, h1_63, hb1_ne, hb1_bnd,
    hb2_h, h2_le, h2_63, hb2_ne, hb2_bnd,
    hb3_h, h3_le, h3_63, hb3_ne, hb3_bnd,
    hbRc_h, hRc_le, hRc_63, hRc_104, hbRc_ne, hbRc_al, hbRc_bnd,
    hb4_h, h4_le, h4_63, hb4_ne, hb4_bnd,
    hb5_h, h5_le, h5_63, hb5_ne, hb5_bnd,
    hppk_bnd, hppk_40, hpkp_bnd, hpkp_24⟩
  have hc1_nz : c1 ≠ 0 := by omega
  have hc2_nz : c2 ≠ 0 := by omega
  have hc3_nz : c3 ≠ 0 := by omega
  have hc4_nz : c4 ≠ 0 := by omega
  have hc5_nz : c5 ≠ 0 := by omega
  have hlen1_mod : (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat =
      bobSd.localIdentityPublic.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hc1_nz, hc2_nz, hc3_nz, hc4_nz, hc5_nz, ↓reduceIte,
    BitVec.add_assoc, BitVec.reduceAdd]
  have hreg_join := ptsToU32_regIds_eq (a.futPtr + 0x248#64) bobSd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_join
  sep_rw [Entails.of_eq hreg_join]
  dsimp only [MdpArgsBlock, PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn]
  sym_open_inv as ⟨pad7Sm, hsm_bnd, hpad7Sm⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmb_pair := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmb_pair
  sep_rw [Entails.of_eq hmb_pair]
  refine reaches_with_wsMdp wsMdpWin_15a8 0x15a8 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven0 => ?_
  have _ := hven0 wsMdpWin_15a8.id 0x58; have _ := hven0 wsMdpWin_15a8.id 0x160
  have _ := hven0 wsMdpWin_15a8.id 0x16c; have _ := hven0 wsMdpWin_15a8.id 0x180
  change rB.sp = spF at hspB; change rB.x26 = spF + 0x370#64 at hx26
  sym_regs
  sym_steps to 0x58
  have hppi_addr : (a.futPtr + 0x398#64) + 0x15a#64 = a.futPtr + 0x4f2#64 := by bv_omega
  have hppi_rem : 48 ≤ rem := by omega
  sym_call (liftMdpAtomOk wsMdpWin_15a8 0x15a8 (by decide)
    (ws_drop_glue_ppi_noop_ok (a.futPtr + 0x398#64) .full 1#8 hctx))
  sym_bind_regs rPpi; have hcsPpi := ‹CalleeSavedPreserved _ _›
  have hsimdPpi : SimdV10To15Eq rb0 rPpi :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdB) hcsPpi)
  sym_steps to 0xc0
  let opkWord : BitVec 64 :=
    0#64 &&& ~~~BitVec.ofNat 64 ((2 ^ 56 - 1) * 2 ^ 8) |||
      ((0#64 ||| rB.x22 <<< 32) >>> 8 &&& BitVec.ofNat 64 (2 ^ 56 - 1)) <<< 8
  have hopk32 : opkWord.truncate 32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp only [opkWord]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · simp [h8, hi]
    · simp [h8, hi]; intro _ _ hge; omega
  let kyberWord : BitVec 64 := 1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)
  have hkyb_eq :
      (1#64 &&& ~~~BitVec.ofNat 64 ((2 ^ 32 - 1) * 2 ^ 32) |||
        (kp.preKeyId.zeroExtend 64 &&& BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32) = kyberWord := by
    dsimp only [kyberWord]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h32 : i < 32
      · simp [h0, h32, hi]
      · simp [h0, h32, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
  have h258_join : (ptsToU64 (a.futPtr + 0x258#64) .full opkWord ∗
      ptsToU64 (a.futPtr + 0x260#64) .full
      (1#64 &&& ~~~BitVec.ofNat 64 ((2 ^ 32 - 1) * 2 ^ 32) |||
        (kp.preKeyId.zeroExtend 64 &&& BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32)) =
      ptsTo (a.futPtr + 0x258#64) .full (leBytes64 opkWord ++ leBytes64 kyberWord) := by
    rw [hkyb_eq]
    have hp := ptsToU64_pair_eq (a.futPtr + 0x258#64) opkWord kyberWord
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp; exact hp
  sep_rw [Entails.of_eq h258_join]
  sym_reclaim spF + 0x90#64, 8
  sym_reclaim spF + 0xa0#64, 8
  sym_reclaim spF + 0xa8#64, 8
  sym_reclaim spF + 0xb0#64, 8
  sym_reclaim spF + 0xb8#64, 8
  sym_reclaim spF + 0xc0#64, 8
  sym_uninit_split spF + 0xa8#64, [4, 4]
  sym_uninit_split spF + 0xc0#64, [4, 4]
  sym_steps to 0x144; sym_branch hbr_none
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero h1_63) hbr_none)
  · sym_steps to 0x158; sym_branch hbr_l1z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l1z; omega
    · have hshim_rem : 0 ≤ rem := Nat.zero_le _
      have halloc_rem : m.mallocStackNeed ≤ rem := by omega
      have hmc_rem : 0 ≤ rem := Nat.zero_le _
      mdp_clone_vec m rb0 hrtPl hrt hm hrts hmax wsMdpWin_15a8 0x15a8
        bobSd.localIdentityPublic b1 h1_lo hlen1_mod paB saB (simdV10To15Eq_upd hsimdPpi)
        rA1 ho1_ne ho1_bnd rM1 hsimdM1 hcsS1 hcsA1 hcsM1
      sym_steps; sym_bind_regs r1858
      exit_mdp_to ctx 0x1858#64
      let pa1 := paB - mallocPhysCost bobSd.localIdentityPublic.length
      let sa1 := saB - mallocSlotsCost bobSd.localIdentityPublic.length
      refine Reaches.mono_pre
        (by dsimp only [WsCloneSrc23, ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl)
        (ws_stageb_clone_1858 m hpool a (rb0 := rb0) (r := r1858) (rem := rem)
          (pa1 := pa1) (sa1 := sa1) (b2 := b2) (b3 := b3) (sc := sc) (bobSd := bobSd)
          hrtPl hven hctx hrt hm hrts hspF_al hsp_lt hfut_lt (by omega)
          h2_lo h2_hi h3_lo h3_hi (by omega) (by omega) hsc_bnd (by omega) (by omega)
          rfl rfl rfl rfl (simdV10To15Eq_upd hsimdM1)
          fun o2 o3 scW scQ1 scQ2 scQ3 scQ4 scQ5 scQ6 bsSc r1a18
            ho2_ne ho2_bnd ho3_ne ho3_bnd hsc_w hsp1a h19_1a h20_1a h25_1a h28_1a h29_1a hsimd1a => ?_)
      dsimp only [WsCloneSrc23]
      let pa3 := pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length -
        mallocPhysCost bobSd.rootKey.length - SMALL_POOL_ENTRY_PHYS -
        amortizedProtoChainClonePhys sc
      let sa3 := sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length -
        mallocSlotsCost bobSd.rootKey.length - SMALL_POOL_ENTRY_SLOTS -
        amortizedProtoChainCloneSlots sc
      refine Reaches.mono_pre
        (by dsimp only [WsCloneSrc45, ptsToU64]; sep_frame; exact Entails.rfl)
        (ws_stageb_clone_1a18 m a (rb0 := rb0) (r := r1a18) (rem := rem)
          (pa3 := pa3) (sa3 := sa3) (b4 := b4) (b5 := b5) (bobSd := bobSd)
          hrtPl hven hctx hrt hm hrts hspF_al hsp_lt hfut_lt (by omega)
          h4_lo h4_hi h5_lo h5_hi (by omega) (by omega) (by omega) (by omega)
          hsp1a h19_1a h29_1a hsimd1a
          fun o4 o5 r1b10 ho4_ne ho4_bnd ho5_ne ho5_bnd
            hsp1b h9_1b h19_1b h20_1b h21_1b h22_1b h23_1b h24_1b h25_1b
            h26_1b h27_1b h28_1b h29_1b hd8_eq hsimd1b => ?_)
      dsimp only [WsCloneSrc45]
      rw [h20_1a] at *
      have hrepack_rec := mdp_repack_rec (block := m.Block) (p := a.futPtr + 0xe0#64)
        (prev := prev) (bobSd := bobSd) (sc := sc) hrec_bnd hsc_s hrc_n hppk_n hpkp_n
        h1_le h1_63 hb1_ne hb1_bnd hc1_nz h2_le h2_63 hb2_ne hb2_bnd hc2_nz
        h3_le h3_63 hb3_ne hb3_bnd hc3_nz hRc_le hRc_63 hRc_104 hbRc_ne hbRc_al hbRc_bnd
        h4_le h4_63 hb4_ne hb4_bnd hc4_nz h5_le h5_63 hb5_ne hb5_bnd hc5_nz hppk_40 hpkp_24
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack_rec
      refine reaches_apply_sub hrepack_rec
        (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub
        (mdp_repack_pm (block := m.Block) (ctPtr := a.ctPtr) (dqCt := dqCt)
          (pm := pm) (innerAddrs := innerAddrs) hsm_bnd hpad7Sm hct_248 hpad7Pm)
        (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq hmb_pair.symm]
      refine Reaches.mono_pre
        (by dsimp only [WsPackUninit, ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl)
        (ws_stageb_pack_1b10 m a (rb0 := rb0) (r := r1b10) (rem := rem)
          (o1 := rA1.x0) (o2 := o2) (o3 := o3) (o4 := o4) (o5 := o5)
          (scW := scW) (scQ1 := scQ1) (scQ2 := scQ2) (scQ3 := scQ3) (scQ4 := scQ4)
          (scQ5 := scQ5) (scQ6 := scQ6) (bsSc := bsSc) (sc := sc) (pm := pm) (bobSd := bobSd)
          hven hctx hspF_al hsp_lt hsc_s hrc_n hppk_n hpkp_n
          h1_lo h1_hi h2_lo h2_hi h3_lo h3_hi h4_lo h4_hi h5_lo h5_hi hver_eq
          ho1_ne ho1_bnd ho2_ne ho2_bnd ho3_ne ho3_bnd ho4_ne ho4_bnd ho5_ne ho5_bnd hsc_w
          hsp1b h9_1b h19_1b h20_1b h21_1b h22_1b h23_1b h24_1b
          (by rw [h25_1b, h25_1a]; rfl)
          h26_1b h27_1b (by rw [h28_1b, h28_1a]) h29_1b hd8_eq hsimd1b
          fun rC hspC h19C h27C h29C hsimdC => ?_)
      dsimp only [WsPackUninit]
      have h298_split :
          ptsTo (a.futPtr + 0x298#64) .full (leBytes128 (kyberWord ++ opkWord)) =
          (ptsToU64 (a.futPtr + 0x298#64) .full opkWord ∗
           ptsToU64 (a.futPtr + 0x2a0#64) .full kyberWord) := by
        rw [AtomSep.Pure.leBytes128_append]
        have hp := (ptsToU64_pair_eq (a.futPtr + 0x298#64) opkWord kyberWord).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp; exact hp
      sep_rw [Entails.of_eq h298_split]
      have h70_split := (ptsToU64_pair_eq (spF + 0x70#64) a.remoteAddrPtr a.localAddrPtr).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h70_split
      sep_rw [Entails.of_eq h70_split]
      refine reaches_forget_keyPair (a.futPtr + 0x398#64) ourSpkKp (by bv_omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_reclaim a.futPtr + 0x250#64, 0x48
      sym_reclaim a.futPtr + 0x2ac#64, 0x52c
      sym_reclaim spF, 0x58
      sym_reclaim spF + 0x80#64, 0x20
      sym_reclaim spF + 0xb8#64, 0x18
      sym_reclaim spF + 0x3e0#64, 0x6b0
      exact Reaches.mono_pre
        (by dsimp only [WeakStatePostCloneStack, MdpArgsBlock, kyberWord,
              ptsToU64, ptsToU32, ptsToU8, spF]
            rw [show a.futPtr + 248#64 - 24#64 = a.futPtr + 224#64 by bv_omega,
              show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 from rfl]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_perm)
        (hk opkWord
          (pa3 - mallocPhysCost bobSd.aliceBaseKey.length - mallocPhysCost bobSd.pqRatchetState.length)
          (sa3 - mallocSlotsCost bobSd.aliceBaseKey.length - mallocSlotsCost bobSd.pqRatchetState.length)
          rC hopk32 (by omega) (by omega) hspC h19C h27C h29C hsimdC)

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a
