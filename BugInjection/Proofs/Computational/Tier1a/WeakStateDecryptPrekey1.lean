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
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
public import LibsignalBinary.Proofs.Cli.RatchetClone0
public import LibsignalBinary.Proofs.Cli.RatchetDrop1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase

/-!
# `Historical/WeakState` `message_decrypt_prekey` Stage A Part 1 (`WeakStateDecryptPrekey1`)

Verifies `WeakState`'s `message_decrypt_prekey<Coins>` closure from entry `+0x0000`
through `load_session = Ok(Some([], curr))`, `is_trusted_identity = Ok(true)`, and
`promote_matching_session = Ok(false)` (`pm.messageVersion ≠ 3#8`) to `+0x0ea8`
(`get_signed_pre_key`).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid MdpPpiEnv neg1_add1_ne_zero
  neg2_add2_ne_zero neg3_add3_ne_zero peerTrustedBool reaches_bupd_sub
  reaches_forget_argsBlock reaches_pers_extract reaches_with_fut_vt
  simdV10To15Eq_upd split_tail40_for_exit
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  RelocAt pure_eq_emp reloc_pair
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  isTrustedIdentitySpec_frameX16 isTrustedIdentitySpec_frameX30
  boxed24AddrTraitSpec_frameX16 boxed24AddrTraitSpec_frameX30
  loadSessionPollSpec_frameX16 loadSessionPollSpec_frameX30
  isTrustedIdentityPollSpec_frameX16 isTrustedIdentityPollSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  sessionRecordPromoteMatchingSpec_frameX16
  sessionRecordPromoteMatchingSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  leBytes128_word128_pair64 readSlice32_leBytes64_quad
  word128_quad64_0 word128_quad64_16 word128_quad64_0_r word128_quad64_16_r
  truncate64_append64 leBytes128_append64 word128_pair64_trunc64

/-! ## 1. Shared Stage A Frames, Combinators & `SessionRecordRawOwn` Relocation -/

abbrev WsStageAOuter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 : MachineRegs)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : SepProp :=
  ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
  ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
  MdpSavedRegs (rb0.sp - 0x70#64) rb0

abbrev WsStageAStack (a : MdpFrontArgs) (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0x90 ∗
  ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
  ptsToUninit (spF + 0x98#64) 8 ∗
  ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
  ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
  ptsToUninit (spF + 0xb8#64) 0x18 ∗
  ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
  ptsToUninit (spF + 0xd8#64) 0xb98

abbrev WsStep23PreFut (a : MdpFrontArgs) : SepProp :=
  ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
  ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
  ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
  ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x391#64) 7 ∗
  ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
  ptsToUninit (a.futPtr + 0x3f8#64) 0x30 ∗
  ptsToUninit (a.futPtr + 0x428#64) 0x40 ∗
  ptsToUninit (a.futPtr + 0x468#64) 0x20 ∗
  ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
  ptsToUninit (a.futPtr + 0x4f1#64) 1 ∗
  ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
  ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5

theorem liftWsMdpSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat)
    (hok : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftMdpSymOk subAtom startOff hok

theorem liftWsMdpAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {tgtId : AtomId} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat)
    (hne : tgtId ≠ subAtom.id := by decide)
    (hok : AbiCallOk onExit (pl.atomAddr tgtId) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr tgtId)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftMdpAtomOk subAtom startOff hne hok

theorem relocHead_sessionRecordRawOwn (block : BitVec 64 → Nat → SepProp)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    RelocHead (fun p => SessionRecordRawOwn block p .full prev curr) 360 IsVecCapWord := by
  have hvec : RelocHead (fun p => RustVecVecU8Own block p .full prev) 16 IsVecCapWord := by
    unfold RustVecVecU8Own
    refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
    intro src dst hdst; simp only [↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hc24, hne, hal, hbnd⟩ => ?_
    have hw0 : IsVecCapWord (BitVec.ofNat 64 cap) := by
      unfold IsVecCapWord vecNoneNicheWord resultOkNeg2Word
      refine ⟨?_, ?_, ?_⟩ <;> bv_omega
    let HeapRest :=
      if cap = 0 then emp
      else RustVecU8SliceOwn block bufPtr .full prev ∗
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * prev.length)) (24 * (cap - prev.length)) ∗
         block bufPtr (24 * cap))
    have hp := relocHead_frame_r HeapRest
      (relocHead_of_word_tail hw0
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 prev.length))))
      src dst hdst
    dsimp only [HeapRest] at hp
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
    refine Entails.trans (by sep_perm) (Entails.trans hp
      (sepExists_mono fun w0 => sepExists_mono fun bs16 => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hle, hc63, hc24, hne, hal, hbnd⟩, emp_sepConj]
    exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  have hopt : RelocAt (fun q => OptSessionStructureOwn block q .full curr) .full 344 := by
    cases curr with
    | none =>
      intro src dst hdst; dsimp only [OptSessionStructureOwn]
      refine sepExists_elim fun t336 => pure_sepConj_elim_left fun ⟨_, hl⟩ => ?_
      have hp := reloc_pair (reloc_u64 .full vecNoneNicheWord)
        (reloc_ptsTo_len .full t336 336 hl) src dst hdst
      dsimp only at hp
      refine Entails.trans hp (sepExists_mono fun bs =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t336))
      rw [pure_eq_emp ⟨hdst, hl⟩, emp_sepConj]; exact Entails.rfl
    | some sd => exact relocAt_of_relocHead (relocHead_sessionStructure block sd)
  intro src dst hdst; dsimp only [SessionRecordRawOwn]
  refine pure_sepConj_elim_left fun _ => ?_
  have hp := relocHead_pair hvec hopt (by decide) src dst hdst
  dsimp only at hp
  simp only [show BitVec.ofNat 64 (8 + 16) = 0x18#64 from rfl] at hp
  refine Entails.trans hp (sepExists_mono fun w0 => sepExists_mono fun bs360 => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp hdst, emp_sepConj]; exact sepImp_mp _ _

/-! ## 2. Step 1: Entry `+0x0000` through `load_session = Ok(Some([], curr))` to `+0x0588` -/

theorem ws_step1_load_some {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 : MachineRegs} {rem pa0 sa0 : Nat}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {chSess : DirChanges}
    {curr : Option ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = a.pollSretPtr) (hx1 : rb0.x1 = a.futPtr)
    (hx2 : rb0.x2 = a.cxPtr)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hv_sess : DirValidRead entries sessionsDirBytes chSess
      (addressTextBytes rName rDev))
    (hbs_deser : ∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] →
      sops.sessDeserBounded bs)
    (hload_some : evalLoadSession sops.sessDec entries chSess rName rDev =
      some (some ([], curr)))
    (hpa0 : 200000 + sops.sessPollPhys ≤ pa0)
    (hsa0 : 64 + sops.sessPollSlots ≤ sa0)
    (hk : 3296 ≤ rb0.sp.toNat →
      ∀ paL saL (wHead w1 : BitVec 64) (tail352 : List (BitVec 8)) (r1 : MachineRegs),
      pa0 - (200000 + sops.sessPollPhys) ≤ paL →
      sa0 - (64 + sops.sessPollSlots) ≤ saL →
      tail352.length = 352 →
      r1.sp = rb0.sp - 0xce0#64 →
      r1.x19 = a.futPtr → r1.x21 = a.futPtr + 0xe0#64 →
      r1.x23 = w1 → r1.x25 = wHead →
      r1.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      r1.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      r1.x28 = a.cxPtr → r1.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r1 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0588#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         ptsToUninit (a.futPtr + 0xe0#64) 16 ∗
         ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
         ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
           ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         ptsToUninit spF 0xd0 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
           .full chSess ∗
         openatCap ∗ fsEntries dqFs entries ∗ m.Heap paL saL ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 3296) ∗
       ptsToUninit a.pollSretPtr 48 ∗ MdpArgsBlock pl a.futPtr a ∗
       ptsToUninit (a.futPtr + 0x70#64) 0x250 ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8
         .full chSess ∗
       openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0 ∗ Keep) post := by
  apply Reaches.assert_pure (φ := 3296 ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hf_le
  let spF := rb0.sp - 0xce0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_368 : (spF + 0x3e0#64).toNat + 368 ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have he0_368 : (a.futPtr + 0xe0#64).toNat + 368 ≤ 2 ^ 64 := by bv_omega
  have hpa24 : mallocPhysCost 24 ≤ pa0 :=
    Nat.le_trans (by decide : mallocPhysCost 24 ≤ 132608) (by omega)
  have hsa24 : mallocSlotsCost 24 ≤ sa0 :=
    Nat.le_trans (by decide : mallocSlotsCost 24 ≤ 32) (by omega)
  sym_uninit_split a.futPtr + 0x70#64, [32, 32, 32, 16, 0x170, 0x70]
  sym_uninit_split a.futPtr + 0x2c1#64, [7, 8, 8, 0x500]
  dsimp only [MdpArgsBlock, CliAddressOwn]
  sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have hrepack_addr := mdp_repack_cliAddr (block := m.Block) (p := a.remoteAddrPtr)
    (dq := dqR) (name := rName) (dev := rDev) hrem32 hl7R
  rw [← BitVec.add_zero (pl.atomAddr messageDecryptPrekeyClosureAtom.id)]
  refine reaches_with_wsMdp wsMdpWin_0000 0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  sym_regs
  (conv => arg 3; simp only [show rem + 3296 = 3296 + rem by omega])
  sym_stack_alloc 3296
  sym_steps to 0x28
  rw [show (rb0.sp - 112#64) - 3184#64 = spF by dsimp only [spF]; bv_omega]
  sym_reclaim spF, 0xc70
  refine reaches_apply_sub (mdp_fold_savedRegs rb0) (by sep_frame; exact Entails.rfl) ?_
  sym_uninit_split spF, [0xd0, 8, 0x138, 32, 4, 0x1ac, 368, 0x720]
  sym_steps; mdp_bind_upd rb0 (simdV10To15Eq_refl rb0) r90 hsimd90
  exit_mdp_to ctx 0x0090#64
  refine reaches_with_wsMdp wsMdpWin_0090 0x90 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode90 _ => ?_
  have _ := hcode90
  sym_steps; mdp_bind_upd rb0 hsimd90 rEc hsimdEc
  exit_mdp_to ctx 0x00ec#64
  refine reaches_pers_extract (vt_slot_load_session_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_load_session (hk := ?_)
  dsimp only
  refine reaches_with_wsMdp wsMdpWin_00ec 0xec 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 _ => ?_
  have _ := hcode1
  have hq00 := (ptsTo_quad64_split a.futPtr a.ctPtr a.remoteAddrPtr
    a.localAddrPtr a.sessionStorePtr).symm
  have hp60 := (mdp_ptsTo_pair64_split (a.futPtr + 0x60#64)
    (pl.atomAddr kyberPreKeyStoreVtAtom.id) a.csprngPtr).symm
  have hq20 := (ptsTo_quad64_split (a.futPtr + 0x20#64)
    (pl.atomAddr sessionStoreVtAtom.id) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr).symm
  have hq40 := (ptsTo_quad64_split (a.futPtr + 0x40#64)
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq00 hp60 hq20 hq40
  sep_rw [Entails.of_eq hq00]; sep_rw [Entails.of_eq hp60]
  sym_steps to 0x1c
  sep_rw [Entails.of_eq hq00.symm]
  sep_rw [Entails.of_eq hq20]; sep_rw [Entails.of_eq hq40]
  sym_steps to 0x30
  simp only [truncate64_append64]
  sym_steps to 0x34; sym_step; sym_bind_regs rCallL
  sep_rw [Entails.of_eq hq20.symm]; sep_rw [Entails.of_eq hq40.symm]
  sep_rw [Entails.of_eq hp60.symm]
  have hsimdCL : SimdV10To15Eq rb0 rCallL := simdV10To15Eq_upd hsimdEc
  simp only [leBytes128_append64, word128_quad64_16_r, leBytes128_word128_pair64]
  refine reaches_apply_sub (mdp_fold_args70 pl a) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_argsBlock a.futPtr a
    (by dsimp only [MdpArgsBlock]; sep_frame; exact Entails.rfl) ?_
  sym_reclaim a.futPtr + 0x2c0#64, 1
  refine reaches_mdp_blr rCallL rem
    (hs.load_session_ok a.sessionStorePtr a.remoteAddrPtr pa0 sa0)
    hspF_al (by dsimp [loadSessionSpec, boxed24AddrTraitSpec]; omega)
    (by dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, hpa24, hsa24⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rL1 hcsL1 => ?_
  dsimp only [loadSessionSpec, boxed24AddrTraitSpec]
  sym_open_inv as ⟨hvt_l1⟩
  have hsimdL1 : SimdV10To15Eq rb0 rL1 := simdV10To15Eq_step hsimdCL hcsL1
  have hx29_init : (rb0.sp - 112#64) + 16#64 = rb0.sp - 0x60#64 := by bv_omega
  sym_regs [hcsL1.x29_eq.trans hx29_init]
  sym_steps to 0x50; sym_step; sym_bind_regs rPollL
  have hmc24 : mallocPhysCost 24 ≤ 132608 ∧ mallocSlotsCost 24 ≤ 32 := by decide
  have hpaPL : sops.sessPollPhys ≤ pa0 - mallocPhysCost 24 := by omega
  have hsaPL : sops.sessPollSlots ≤ sa0 - mallocSlotsCost 24 := by omega
  refine reaches_apply_sub
    (mdp_cliAddr_ref_in (block := m.Block) (p := a.remoteAddrPtr) (dq := dqR)
      (name := rName) (dev := rDev) hrem32)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mdp_blr rPollL rem
    (hs.poll_load_session_ok (spF + 0x3e0#64) rL1.x0 a.sessionStorePtr
        a.remoteAddrPtr .full dqR dqFs entries chSess rName rDev
        (pa0 - mallocPhysCost 24) (sa0 - mallocSlotsCost 24))
    hspF_al (by dsimp [loadSessionPollSpec]; omega)
    (by dsimp only [loadSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_368, hrn_len, hv_sess,
          hbs_deser, hpaPL, hsaPL⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rL2 hcsL2 => ?_
  dsimp only [loadSessionPollSpec, CliAddressRef]
  sym_open_inv as ⟨paL, saL, hpaL, hsaL, _⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdL1 hcsL2
  refine reaches_apply_sub hrepack_addr (by sep_frame; try exact Entails.rfl) ?_
  rw [hload_some]
  dsimp only [LoadSessionPollResultOwn]
  refine reaches_apply_sub
    (relocHead_sessionRecordRawOwn m.Block [] curr (spF + 0x3e0#64) (a.futPtr + 0xe0#64) he0_368)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wHead, bs360, hwHead, hbs360⟩
  have h360_sp := split_360_8_40_312 ((spF + 0x3e0#64) + 8#64) hbs360
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h360_sp
  sep_rw [Entails.of_eq h360_sp]
  sym_regs
  dsimp only [spF]; sym_steps; sym_branch hbr3; swap
  · exact False.elim (neg3_add3_ne_zero hwHead.2.2 (by simpa using hbr3))
  · sym_bind_regs rP0
    have hsimdP0 : SimdV10To15Eq rb0 rP0 := simdV10To15Eq_upd hsimdL2
    exit_mdp_to ctx 0x01ec#64
    let w1 := word64OfBytesLE bs360 0
    let t40 := (bs360.drop 8).take 40
    let t312 := bs360.drop 48
    have hl40 : t40.length = 40 := by simp [t40, hbs360]
    have hl312 : t312.length = 312 := by simp [t312, hbs360]
    have ht40_sp := split_tail40_for_exit ((rb0.sp - 0xce0#64) + 0x3f0#64) hl40
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht40_sp
    sep_rw [Entails.of_eq ht40_sp]
    have hraw := boxedFut24Addr_to_raw m.Block rL1.x0 a.sessionStorePtr a.remoteAddrPtr 1#8
    refine reaches_bupd_sub hraw (by sep_frame; exact Entails.rfl) ?_
    dsimp only [BoxedFutRawOwn]
    sym_open_inv as ⟨hls_ne, _, _⟩
    refine reaches_with_fut_vt hs.vt_load_session (hk := ?_)
    dsimp only
    refine reaches_with_wsMdp wsMdpWin_01ec 0x1ec 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
    have _ := hcode2
    have hv28 := hven2 wsMdpWin_01ec.id 0x28
    have hv54 := hven2 wsMdpWin_01ec.id 0x54
    have _ := hv28; have _ := hv54
    have hmc1 : t312.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
      hl312
    have hmc2 : ((rb0.sp - 0xce0#64) + 0xd8#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
      bv_omega
    have hmc3 : ((rb0.sp - 0xce0#64) + 0x418#64).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
      bv_omega
    sym_steps
    sym_call (liftMdpSymOk wsMdpWin_01ec 0x1ec
      (mdp_memcpy_uninit_ok .full t312 hpl hrt))
    mdp_bind_call rb0 hsimdP0 rMc hcsMc hsimdMc
    sym_steps to 0x38; mdp_bind_upd rb0 hsimdMc rPreD hsimdPD
    mdp_fut_drop_noop pl ctx wsMdpWin_01ec 0x1ec rPreD spF rem hspF_al
      0x40 0x44#64 hs.fut_drop_noop_ok rD hcsD
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    have hw22_pre : rD.x22 = (word32OfBytesLE t40 0).zeroExtend 64 := hcsD.x22_eq
    sym_regs
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftMdpSymOk wsMdpWin_01ec 0x1ec
      (ptsTo_drop_future_dealloc m rL1.x0 24 paL saL hpl hrt hm))
    mdp_bind_call rb0 hsimdD rF hcsF hsimdF
    sym_steps; sym_branch hbr2; swap
    · exact False.elim (neg2_add2_ne_zero hwHead.2.1 (by simpa using hbr2))
    · sym_bind_regs r4bc
      exit_mdp_to ctx 0x04bc#64
      sym_uninit_split a.futPtr + 0xe0#64, [16, 4, 16, 16, 4, 312]
      refine reaches_with_wsMdp wsMdpWin_04bc 0x4bc 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] _ hven4 => ?_
      have _ := hven4 wsMdpWin_04bc.id 0x34
      have hmc4_1 : t312.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat :=
        hl312
      have hmc4_2 : (a.futPtr + 280#64).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
        bv_omega
      have hmc4_3 : ((rb0.sp - 0xce0#64) + 216#64).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 312#64)).toNat ≤ 2 ^ 64 := by
        bv_omega
      sym_steps; sym_branch hbr1
      · exact False.elim (neg1_add1_ne_zero hwHead.1 (by simpa using hbr1))
      · sym_steps
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_call (liftMdpSymOk wsMdpWin_04bc 0x4bc
          (mdp_memcpy_uninit_ok .full t312 hpl hrt))
        mdp_bind_call rb0 (simdV10To15Eq_upd hsimdF) rM4 hcsM4 hsimdM4
        sym_steps; sym_bind_regs r588
        exit_mdp_to ctx 0x0588#64
        have hf0_pack :
            (ptsToU32 (a.futPtr + 0xf0#64) .full (word32OfBytesLE t40 0) ∗
             ptsTo (a.futPtr + 0xf4#64) .full (leBytes128 (word128OfBytesLE (t40.drop 4) 0)) ∗
             ptsToU128 (a.futPtr + 0x104#64) .full (word128OfBytesLE (t40.drop 20) 0) ∗
             ptsToU32 (a.futPtr + 0x114#64) .full (word32OfBytesLE (t40.drop 36) 0) ∗
             ptsTo (a.futPtr + 0x118#64) .full t312) =
            ptsTo (a.futPtr + 0xf0#64) .full (t40 ++ t312) := by
          dsimp only [ptsToU128]
          have ht := (split_tail40_for_exit (a.futPtr + 0xf0#64) hl40).symm
          dsimp only [ptsToU128] at ht
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht
          have hm := (ptsTo_append (addr := a.futPtr + 0xf0#64) (dq := .full)
            (bs1 := t40) (bs2 := t312) (by simp [hl40, hl312])).symm
          rw [hl40, show (a.futPtr + 0xf0#64) + 40#64 = a.futPtr + 0x118#64 by bv_omega] at hm
          rw [← hm, ← ht]; simp only [sepConj_assoc]
        have hbs360_eq : leBytes64 w1 ++ (t40 ++ t312) = bs360 := by
          have h8 : leBytes64 w1 = bs360.take 8 := by
            dsimp only [w1]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
          have h40 : t40 ++ t312 = bs360.drop 8 := by
            dsimp only [t40, t312]; rw [show (48 : Nat) = 8 + 40 from rfl, ← List.drop_drop]
            exact List.take_append_drop 40 _
          rw [h8, h40, List.take_append_drop]
        have htl352 : (t40 ++ t312).length = 352 := by simp [hl40, hl312]
        dsimp only [ptsToU32, ptsToU128] at hf0_pack
        sep_rw [Entails.of_eq hf0_pack]
        rw [← hbs360_eq]
        sym_reclaim a.futPtr + 0x2c1#64, 0x517
        sym_reclaim (rb0.sp - 0xce0#64) + 0xd8#64, 0xb98
        exact Reaches.mono_pre (by dsimp only [MdpArgsBlock, ptsToU64]; sep_cancel)
          (hk hf_le paL saL wHead w1 (t40 ++ t312) r588 (by omega) (by omega) htl352
            rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdM4))

/-! ## 3. Step 2: `0x0588` through `is_trusted_identity = Ok(true)` to `0x0818` -/

theorem ws_step2_is_trusted {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {wHead w1 : BitVec 64} {tail352 : List (BitVec 8)}
    {curr : Option ProtoSessionData}
    {dqCt dqR dqIdPeers dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {ik : IdentityKey} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {peerOpt : Option IdentityKey}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (htl352 : tail352.length = 352)
    (hrn_len : rName.length ≤ 8180)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (htrusted : peerTrustedBool peerOpt ik = true)
    (hpa1 : 200000 + sops.pollPhys ≤ pa1) (hsa1 : 64 + sops.pollSlots ≤ sa1)
    (hsp1 : r1.sp = rb0.sp - 0xce0#64) (hx19 : r1.x19 = a.futPtr)
    (hx21 : r1.x21 = a.futPtr + 0xe0#64) (hx23 : r1.x23 = w1)
    (hx25 : r1.x25 = wHead) (hx26 : r1.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx28 : r1.x28 = a.cxPtr) (hx29 : r1.x29 = rb0.sp - 0x60#64)
    (hsimd1 : SimdV10To15Eq rb0 r1)
    (hk : ∀ pa2 sa2 (r2 : MachineRegs),
      pa1 - (200000 + sops.pollPhys) ≤ pa2 →
      sa1 - (64 + sops.pollSlots) ≤ sa2 →
      r2.sp = rb0.sp - 0xce0#64 →
      r2.x8 = a.kyberPreKeyStorePtr → r2.x9 = a.ctPtr →
      r2.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id →
      r2.x11 = a.preKeyStorePtr → r2.x12 = a.remoteAddrPtr →
      r2.x13 = pl.atomAddr preKeyStoreVtAtom.id →
      r2.x14 = a.localAddrPtr → r2.x15 = a.identityStorePtr →
      r2.x16 = pl.atomAddr identityStoreVtAtom.id →
      r2.x19 = a.futPtr → r2.x22 = a.signedPreKeyStorePtr →
      r2.x23 = a.futPtr + 0xe0#64 →
      r2.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      r2.x27 = a.futPtr + 0x4f2#64 → r2.x28 = a.cxPtr →
      r2.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r2 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0818#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ WsStageAOuter m a rb0 [] curr ∗
         WsStep23PreFut a ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToUninit (spF + 0xb8#64) 0x18 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
         DirOwn m.Block (a.identityStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
           dqIdPeers chIdPeers ∗
         openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0588#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       ptsToUninit (a.futPtr + 0xe0#64) 16 ∗
       ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
       ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
         ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr) ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit spF 0xd0 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt ik ∗
       DirOwn m.Block (a.identityStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10
         dqIdPeers chIdPeers ∗
       openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  dsimp only
  set spF := rb0.sp - 0xce0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    unfold MdpFrontArgsValid at ha; omega
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_48 : (spF + 0x3e0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa32 : mallocPhysCost 32 ≤ pa1 :=
    Nat.le_trans (by decide : mallocPhysCost 32 ≤ 132608) (by omega)
  have hsa32 : mallocSlotsCost 32 ≤ sa1 :=
    Nat.le_trans (by decide : mallocSlotsCost 32 ≤ 32) (by omega)
  sym_uninit_split a.futPtr + 0x2c1#64,
    [7, 16, 8, 8, 32, 32, 8, 32, 32, 16, 8, 8, 1, 7, 8, 8, 0x50, 0x30,
     8, 8, 8, 8, 8, 8, 8, 8, 0x20, 8, 8, 8, 8, 8, 0x41, 1, 1, 0x2e5]
  sym_uninit_split spF, [0x90, 8, 8, 8, 16, 16, 8]
  sym_uninit_split spF + 0xd8#64, [0x308, 48, 0x860]
  refine reaches_pers_extract (vt_slot_is_trusted_id_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_is_trusted_id (hk := ?_)
  dsimp only
  dsimp only [MdpArgsBlock, CliAddressOwn]
  sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  have hrepack_addr := mdp_repack_cliAddr (block := m.Block) (p := a.remoteAddrPtr)
    (dq := dqR) (name := rName) (dev := rDev) hrem32 hl7R
  refine reaches_with_wsMdp wsMdpWin_0588 0x588 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  have hp70 := (mdp_ptsTo_pair64_split (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr).symm
  have hp98 := (mdp_ptsTo_pair64_split (a.futPtr + 0x98#64) a.identityStorePtr
    (pl.atomAddr identityStoreVtAtom.id)).symm
  have hpa8 := (mdp_ptsTo_pair64_split (a.futPtr + 0xa8#64) a.preKeyStorePtr
    (pl.atomAddr preKeyStoreVtAtom.id)).symm
  have hpb8 := (mdp_ptsTo_pair64_split (a.futPtr + 0xb8#64) a.signedPreKeyStorePtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id)).symm
  have hpc8 := (mdp_ptsTo_pair64_split (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp70 hp98 hpa8 hpb8 hpc8
  sep_rw [Entails.of_eq hp70]; sep_rw [Entails.of_eq hp98]
  sep_rw [Entails.of_eq hpa8]; sep_rw [Entails.of_eq hpb8]
  sep_rw [Entails.of_eq hpc8]
  sym_regs
  sym_steps to 0x3c
  sep_rw [Entails.of_eq hp70.symm]; sep_rw [Entails.of_eq hp98.symm]
  sep_rw [Entails.of_eq hpa8.symm]; sep_rw [Entails.of_eq hpb8.symm]
  sep_rw [Entails.of_eq hpc8.symm]
  have hpack_rec :
      (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 wHead ++ leBytes64 w1) ∗
       ptsTo (a.futPtr + 0xf0#64) .full tail352 ∗
       ((ptsToU64 (a.futPtr + 0xe0#64) .full wHead ∗
         ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) -∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr)) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr := by
    rw [mdp_ptsTo_pair64_split (a.futPtr + 0xe0#64) wHead w1,
      show (a.futPtr + 0xe0#64) + 8#64 = a.futPtr + 0xe8#64 by bv_omega]
    have hm := (ptsTo_append (addr := a.futPtr + 0xe8#64) (dq := .full)
      (bs1 := leBytes64 w1) (bs2 := tail352) (by simp [htl352])).symm
    rw [show (leBytes64 w1).length = 8 from rfl,
      show (a.futPtr + 0xe8#64) + 8#64 = a.futPtr + 0xf0#64 by bv_omega] at hm
    dsimp only [ptsToU64] at hm ⊢
    sep_rw [Entails.of_eq hm]
    exact Entails.trans (by sep_perm)
      (sepImp_mp (ptsTo (a.futPtr + 0xe0#64) .full (leBytes64 wHead) ∗
        ptsTo (a.futPtr + 0xe8#64) .full (leBytes64 w1 ++ tail352)) _)
  refine reaches_apply_sub hpack_rec (by sep_frame; exact Entails.rfl) ?_
  simp only [leBytes128_append64]
  rw [mdp_ptsTo_pair64_split (a.futPtr + 0x2c8#64),
    ptsTo_quad64_split (a.futPtr + 0x2e8#64),
    ptsTo_quad64_split (a.futPtr + 0x308#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hq2d0 := (ptsTo_quad64_split (a.futPtr + 0x2d0#64) a.remoteAddrPtr
    a.localAddrPtr (a.futPtr + 0xe0#64) a.identityStorePtr).symm
  have hq2f0 := (ptsTo_quad64_split (a.futPtr + 0x2f0#64)
    (pl.atomAddr identityStoreVtAtom.id) a.preKeyStorePtr
    (pl.atomAddr preKeyStoreVtAtom.id) a.signedPreKeyStorePtr).symm
  have hp310 := (mdp_ptsTo_pair64_split (a.futPtr + 0x310#64)
    (pl.atomAddr signedPreKeyStoreVtAtom.id) a.kyberPreKeyStorePtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq2d0 hq2f0 hp310
  sep_rw [Entails.of_eq hq2d0]
  sym_steps to 0x40
  sep_rw [Entails.of_eq hq2d0.symm]
  sep_rw [Entails.of_eq hq2f0]; sep_rw [Entails.of_eq hp310]
  sym_steps to 0x7c
  simp only [truncate64_append64, word128_quad64_16_r, leBytes128_word128_pair64]
  sym_steps to 0x80; sym_step; sym_bind_regs rCallT
  sep_rw [Entails.of_eq hq2f0.symm]; sep_rw [Entails.of_eq hp310.symm]
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd hsimd1
  refine reaches_mdp_blr rCallT rem
    (hs.is_trusted_id_ok a.identityStorePtr a.remoteAddrPtr
        (a.ctPtr + 0xc8#64) 1#8 pa1 sa1)
    hspF_al (by dsimp [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, hpa32, hsa32⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rT1 hcsT1 => ?_
  dsimp only [isTrustedIdentitySpec]
  sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  sym_regs
  sym_steps to 0x98; sym_step; sym_bind_regs rPollT
  have hmc32 : mallocPhysCost 32 = 132608 ∧ mallocSlotsCost 32 = 32 := by decide
  have hpaPT : sops.pollPhys ≤ pa1 - mallocPhysCost 32 := by omega
  have hsaPT : sops.pollSlots ≤ sa1 - mallocSlotsCost 32 := by omega
  refine reaches_apply_sub
    (mdp_cliAddr_ref_in (block := m.Block) (p := a.remoteAddrPtr) (dq := dqR)
      (name := rName) (dev := rDev) hrem32)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mdp_blr rPollT rem
    (hs.poll_is_trusted_id_ok (spF + 0x3e0#64) rT1.x0 a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8 dqIdPeers dqR dqCt dqFs
        entries chIdPeers rName rDev ik
        (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
    hspF_al (by dsimp [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hid_80, hrn_len, hv_peers,
          hpaPT, hsaPT⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rT2 hcsT2 => ?_
  dsimp only [isTrustedIdentityPollSpec, CliAddressRef]
  sym_open_inv as ⟨paT, saT, hpaT, hsaT, _⟩
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdT1 hcsT2
  refine reaches_apply_sub hrepack_addr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32Trust_to_raw m.Block rT1.x0 a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]
  sym_open_inv as ⟨htr_ne, _, _⟩
  rw [hpeer]; dsimp only [Option.map]
  have htr_eq :
      PollReadyBoolResultOwn m.Block (spF + 0x3e0#64) (some (peerTrustedBool peerOpt ik)) ⊢
      PollReadyBoolResultOwn m.Block (spF + 0x3e0#64) (some true) := by
    rw [htrusted]; exact Entails.rfl
  refine reaches_apply_sub htr_eq (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PollReadyBoolResultOwn]
  simp only [↓reduceIte]
  sym_open_inv as ⟨tail39, _, hl39⟩
  have ht39_sp := split_tail39_trust ((spF + 0x3e0#64) + 9#64) hl39
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht39_sp
  sep_rw [Entails.of_eq ht39_sp]
  sym_regs
  dsimp only [spF]
  sym_steps; mdp_bind_upd rb0 hsimdT2 r638 hsimd638
  exit_mdp_to ctx 0x0638#64
  refine reaches_with_fut_vt hs.vt_is_trusted_id (hk := ?_)
  dsimp only
  refine reaches_with_wsMdp wsMdpWin_0638 0x638 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode6 hven6 => ?_
  have _ := hcode6
  have hv5c := hven6 wsMdpWin_0638.id 0x5c
  have _ := hv5c
  sym_steps to 0x40; mdp_bind_upd rb0 hsimd638 rPreD hsimdPD
  mdp_fut_drop_and_free pl ctx wsMdpWin_0638 0x638 m rb0 rPreD hsimdPD spF rem
    hspF_al 0x48 0x4c#64 hs.fut_drop_noop_ok rT1.x0 32 paT saT hpl hrt hm
    rD hcsD rF hcsF hsimdF
  simp only [leBytes128_append64]
  rw [ptsTo_quad64_split (a.futPtr + 0x330#64),
    ptsTo_quad64_split (a.futPtr + 0x350#64),
    mdp_ptsTo_pair64_split (a.futPtr + 0x370#64),
    mdp_ptsTo_pair64_split ((rb0.sp - 0xce0#64) + 0xa8#64),
    mdp_ptsTo_pair64_split ((rb0.sp - 0xce0#64) + 0xb8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_bind_regs r818
  exit_mdp_to ctx 0x0818#64
  sym_reclaim a.futPtr + 0x2c8#64, 0x68
  sym_reclaim a.futPtr + 0x338#64, 0x50
  sym_reclaim a.futPtr + 0x398#64, 0x60
  sym_reclaim a.futPtr + 0x428#64, 0x40
  sym_reclaim a.futPtr + 0x488#64, 0x69
  sym_reclaim (rb0.sp - 0xce0#64) + 0xa0#64, 8
  sym_reclaim (rb0.sp - 0xce0#64) + 0xb8#64, 0x18
  sym_reclaim (rb0.sp - 0xce0#64) + 0xd8#64, 0xb98
  exact Reaches.mono_pre
    (by dsimp only [WsStageAOuter, WsStep23PreFut, MdpArgsBlock, ptsToU8, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_cancel)
    (hk paT saT r818 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))

/-! ## 4. Step 3: `0x0818` through `promote_matching_session = Ok(false)` to `0x0ea8` -/

theorem ws_step3_promote_matching {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre Keep : SepProp} {rb0 r2 : MachineRegs} {rem pa2 sa2 : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {curr : Option ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (ha : MdpFrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hpa2 : 200000 + pops.callPhys ≤ pa2) (hsa2 : 64 + pops.callSlots ≤ sa2)
    (hpm_bnd : pops.promoteMatchingBounded [] curr)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], curr))
    (hver_ne3 : pm.messageVersion ≠ 3#8)
    (hsp2 : r2.sp = rb0.sp - 0xce0#64)
    (hx8 : r2.x8 = a.kyberPreKeyStorePtr) (hx9 : r2.x9 = a.ctPtr)
    (hx10 : r2.x10 = pl.atomAddr kyberPreKeyStoreVtAtom.id)
    (hx11 : r2.x11 = a.preKeyStorePtr) (hx12 : r2.x12 = a.remoteAddrPtr)
    (hx13 : r2.x13 = pl.atomAddr preKeyStoreVtAtom.id)
    (hx14 : r2.x14 = a.localAddrPtr) (hx15 : r2.x15 = a.identityStorePtr)
    (hx16 : r2.x16 = pl.atomAddr identityStoreVtAtom.id)
    (hx19 : r2.x19 = a.futPtr) (hx22 : r2.x22 = a.signedPreKeyStorePtr)
    (hx23 : r2.x23 = a.futPtr + 0xe0#64)
    (hx24 : r2.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hx27 : r2.x27 = a.futPtr + 0x4f2#64) (hx28 : r2.x28 = a.cxPtr)
    (hx29 : r2.x29 = rb0.sp - 0x60#64) (hsimd2 : SimdV10To15Eq rb0 r2)
    (hk : ∀ pa3 sa3 (r3 : MachineRegs),
      pa2 - (200000 + pops.callPhys) ≤ pa3 →
      sa2 - (64 + pops.callSlots) ≤ sa3 →
      r3.sp = rb0.sp - 0xce0#64 → r3.x8 = a.ctPtr →
      r3.x19 = a.futPtr → r3.x22 = a.signedPreKeyStorePtr →
      r3.x23 = a.futPtr + 0x398#64 →
      r3.x24 = pl.atomAddr signedPreKeyStoreVtAtom.id →
      r3.x27 = a.futPtr + 0x4f2#64 → r3.x28 = a.cxPtr →
      r3.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r3 →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ea8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ WsStageAOuter m a rb0 [] curr ∗
         MdpPpiEnv pl a ∗
         ptsToUninit (a.futPtr + 0x398#64) 0x60 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         WsStageAStack a spF ∗ m.Heap pa3 sa3 ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0818#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ WsStageAOuter m a rb0 [] curr ∗
       WsStep23PreFut a ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToUninit spF 0x90 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
       ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xb8#64) 0x18 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗ m.Heap pa2 sa2 ∗ Keep) post := by
  dsimp only [WsStageAOuter, WsStep23PreFut]
  set spF := rb0.sp - 0xce0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_16 : (spF + 0x3e0#64).toNat + 16 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  sym_uninit_split a.futPtr + 0x3f8#64, [8, 8, 8, 8, 8, 8]
  sym_uninit_split a.futPtr + 0x468#64, [8, 8, 8, 8]
  sym_uninit_split spF + 0xd8#64, [0x308, 16, 0x880]
  dsimp only [PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm := mdp_repack_pm_top (block := m.Block) (ctPtr := a.ctPtr)
    (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) hct_248 hpad7Pm
  refine reaches_with_wsMdp wsMdpWin_0818 0x818 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hv34 := hven1 wsMdpWin_0818.id 0x34
  have hv54 := hven1 wsMdpWin_0818.id 0x54
  have _ := hv34; have _ := hv54
  sym_regs
  have hpa33 : mallocPhysCost 33 ≤ pa2 :=
    Nat.le_trans (by decide : mallocPhysCost 33 ≤ 200000) (by omega)
  have hsa33 : mallocSlotsCost 33 ≤ sa2 :=
    Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 64) (by omega)
  have hst33 : 32 + m.mallocStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_0818 0x818
    (hp.public_key_serialize_ok (a.ctPtr + 168#64) dqCt pm.baseKey pa2 sa2))
  mdp_bind_call rb0 hsimd2 rSer hcsSer hsimdSer
  dsimp only [BoxSliceRegsOwn]
  sym_open_inv as ⟨hbk_lt63, hbk_ne, hbk_lt, hbk_len_reg⟩
  have hser33 : pm.baseKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize]
  rw [hser33] at hbk_len_reg
  simp only [hser33, show ¬(33 = 0) by decide, ↓reduceIte]
  have hbk_ne0 : (33#64 : BitVec 64) ≠ 0#64 := by decide
  sym_regs
  sym_steps
  have hw1_ver : ((pm.messageVersion.zeroExtend 64).truncate 32).zeroExtend 64 =
      BitVec.ofNat 64 pm.messageVersion.toNat := by
    apply BitVec.eq_of_toNat_eq
    have hlt : pm.messageVersion.toNat < 256 := pm.messageVersion.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pm.messageVersion.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pm.messageVersion.toNat < 2 ^ 32)]
  have hver_lt63 : pm.messageVersion.toNat < 2 ^ 63 :=
    Nat.lt_trans pm.messageVersion.isLt (by decide)
  have hbk_lt63 : pm.baseKey.serialize.length < 2 ^ 63 := by rw [hser33]; decide
  have hmc33 : mallocPhysCost 33 ≤ 200000 ∧ mallocSlotsCost 33 ≤ 64 := by decide
  have hpa_pm : pops.callPhys ≤ pa2 - mallocPhysCost 33 := by omega
  have hsa_pm : pops.callSlots ≤ sa2 - mallocSlotsCost 33 := by omega
  have hst_pm : pops.callStack ≤ rem := by omega
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have := ha.2.2.2.2.1; bv_omega
  have hx3_ser : (33#64 : BitVec 64) = BitVec.ofNat 64 pm.baseKey.serialize.length := by
    rw [hser33]
  sym_call (liftWsMdpSymOk wsMdpWin_0818 0x818
    (hp.session_record_promote_matching_ok (spF + 0x3e0#64) (a.futPtr + 0xe0#64)
      rSer.x0 .full [] curr pm.messageVersion.toNat pm.baseKey.serialize
      (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)))
  mdp_bind_call rb0 hsimdSer rPm hcsPm hsimdPm
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  rw [hpm_false]
  dsimp only [PromoteMatchingResultOwn, Bool.false_eq_true, ↓reduceIte]
  sym_open_inv as ⟨pad7M, _, hpad7M⟩
  refine reaches_forget_ptsTo_len rSer.x0 (bs := pm.baseKey.serialize) 33 hser33
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_bind_regs r8c4
  exit_mdp_to ctx 0x08c4#64
  refine reaches_with_wsMdp wsMdpWin_08c4 0x8c4 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2
  sym_steps; sym_bind_regs r9b8
  exit_mdp_to ctx 0x09b8#64
  refine reaches_with_wsMdp wsMdpWin_09b8 0x9b8 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 hven3 => ?_
  have _ := hcode3
  have hv14 := hven3 wsMdpWin_09b8.id 0x14
  have _ := hv14
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftWsMdpSymOk wsMdpWin_09b8 0x9b8
    (ptsTo_drop_future_dealloc m rSer.x0 33 paP saP hpl hrt hm))
  mdp_bind_call rb0 (simdV10To15Eq_upd (simdV10To15Eq_upd hsimdPm)) rD hcsD hsimdD
  sym_steps; sym_branch hv3
  · sym_bind_regs rEa8
    exit_mdp_to ctx 0x0ea8#64
    refine reaches_apply_sub hrepack_pm
      (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
    sym_reclaim spF + 0xd8#64, 0xb98
    exact Reaches.mono_pre
      (by dsimp only [WsStageAOuter, WsStageAStack, MdpPpiEnv, ptsToU8, ptsToU64, spF]; sep_cancel)
      (hk paP saP rEa8 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (simdV10To15Eq_upd hsimdD))
  · exfalso
    apply hver_ne3
    have hz : BitVec.zeroExtend 32 pm.messageVersion = 3#32 := bne_eq_false_iff_eq.mp hv3
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat hz
    have hlt32 : pm.messageVersion.toNat < 2 ^ 32 := by have := pm.messageVersion.isLt; omega
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32, BitVec.toNat_ofNat] at ht
    exact ht

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
