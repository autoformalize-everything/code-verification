/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PoolAlloc2b
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainRecv
meta import LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve

/-!
# Pooled `Chain::recv_key` Panic Classification & Contracts (`Cli.LinkSpqrPanicsRecvPool`)

Proves `recvKey_panic_cases_of_chainOk` and the pooled `12.0 MB` / `1,620`-slot location-aware
`AbiCallOk` divergence contracts for `chainRecvKeyAtom` (`Chain::recv_key`) under `ChainOk` and
`RecvSmallTight`: `chain_recv_key_panic_shared_ok` and `chain_recv_key_panic_sharedOnce_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk CalleeSavedPreserved GName MachineRegs SepProp SepPersistent
  StackBelow Entails Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Direction ChainError ChainResult ChainParamsPB
  KeyHistory ChainEpochDirection Chain chainNextInfo spqrHkdfWith)
open CryptoVerification.SpqrV1Sync.ChainSync (dparams histEntry keyAt seedAt ChainOk HistRepr
  recvDir_key)
open LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase (length_nextAt length_seedAt length_keyAt
  dparams_maxOoo dparams_maxJump)
open CryptoVerification.SpqrV1Sync.SendTotal (RecvSmallTight crcv_epochIdx_eq)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK CliPanicLocContracts)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochDirOwn ChainEpochOwn ChainOwn
  extMemcpySym)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom sliceConcatAtom hkdfToSliceAtom
  cst32Off0Atom SpqrChainPlacement SpqrChainCodeCtx hkdfToSliceCallSpec
  vecDequeChainEpochOwn_eq_exists_cap add_ofNat_bound addr_add_nat_add length_toBEBytes)
open LibsignalBinary.Proofs.Spqr.KeyHistory (add_one_32_beq_zero_false)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (reaches_bind_framed reaches_forget_ptsTo
  reaches_merge_uninit)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (reaches_split_uninit reaches_join_ptsTo
  reaches_split_ptsTo)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (spqrByteVec_body_eq csel_slotIdx_madd)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (vecDequeWithCap_eq_exists_at vecDequeAt_focus_nth
  mvn_add_epochIdx)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyReserve (RecvCsPreserved ctr_ne_max_of_lt
  recv_prev_write32)
open LibsignalBinary.Proofs.Spqr.ChainRecvKeyAdvance (bv_umulh_div36_mul36_eq tr32_ze64
  csel64_maxJump_eq csel64_maxOoo_eq ord_cmp_u32_flags VecDequeBody unpack_vecDequeAt)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (SpqrPoolEnv sharedPool_to_deserHeap0)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2a (prevPotPhys prevPotSlots6400 prevPotPhys_le
  prevPotSlots6400_le next_key_internal_pool_atom_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2b (recv_prev_reserve4_pool
  recv_prev_write4_reserve32_pool)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS
  chainRecvKeyPoolSN chainRecvKeySmallB chainRecvKeyPoolPhys chainRecvKeyPoolSlots
  epochIdx_ok_bounds)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (abiCallOk_frame_conseq mSharedSha mSharedSha_heap
  mSharedOnce mSharedOnce_heap)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (CliSpqrPanicPlacement CliSpqrPanicRoCtx
  cliSpqrPanic_loc_contexts panicConstAddAt_of_loc' reaches_false_of_call)

attribute [local simp]
  Protocol.DoubleRatchet2i.panicConstAtSpec_frameX16
  Protocol.DoubleRatchet2i.panicConstAtSpec_frameX30
  Spqr.PoolAlloc2a.nextKeyInternalPoolSpec_frameX16
  Spqr.PoolAlloc2a.nextKeyInternalPoolSpec_frameX30

/-! ## 1. Pure Panic Classification & Pooled `AbiSpec` -/

private theorem histRepr_mod36 {F : ShaCompress} {seed : List (BitVec 8)} {S : Finset Nat}
    {h : KeyHistory} (hrepr : HistRepr F seed S h) : h.data.length % 36 = 0 := by
  rcases hrepr with ⟨L, _, _, hdata⟩
  have hent : ∀ j, (histEntry j (keyAt F seed (j - 1))).length = 36 := fun j => by
    unfold histEntry; rw [List.length_append, length_toBEBytes, length_keyAt]
  have hlen : ∀ xs : List Nat,
      (xs.map fun j => histEntry j (keyAt F seed (j - 1))).flatten.length = 36 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons j ys ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      rw [hent j, ih]; omega
  rw [hdata, hlen L]; omega

private theorem getLoop_isPanic_false (self : KeyHistory) (atIdx : BitVec 32)
    (want : List (BitVec 8)) (params : ChainParamsPB) :
    ∀ (n i : Nat), self.data.length - i ≤ n →
      (KeyHistory.getLoop self atIdx want params i).isPanic = false
  | 0, i, h => by
    rw [KeyHistory.getLoop]
    simp [show ¬ (i < self.data.length) by omega, ChainResult.isPanic, ChainError.isPanic]
  | n + 1, i, h => by
    rw [KeyHistory.getLoop]
    by_cases hi : i < self.data.length
    · simp only [hi, ↓reduceDIte]
      split
      · rfl
      · exact getLoop_isPanic_false self atIdx want params n (i + KeyHistory.KEY_SIZE)
          (by simp [KeyHistory.KEY_SIZE]; omega)
    · simp [hi, ChainResult.isPanic, ChainError.isPanic]

/-- Exhaustive classification of `Chain.recvKey` panics under `ChainOk` and `RecvSmallTight`. -/
theorem recvKey_panic_cases_of_chainOk {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain} {epoch : Epoch} {idx : BitVec 32}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
    (hp : (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true) :
    (epoch == 0#64 && idx == 0#32) = false ∧ ch.params = dparams ∧
    ∃ epochIndex targetLink,
      ch.epochIdx epoch = .ok epochIndex ∧ ch.links[epochIndex]? = some targetLink ∧
      targetLink.recv.next.length = 32 ∧ targetLink.recv.prev.data.length % 36 = 0 ∧
      targetLink.recv.prev.data.length ≤ 79236 ∧
      ((idx < targetLink.recv.ctr ∧ 2 ^ 32 ≤ 2000 + idx.toNat) ∨
       (targetLink.recv.ctr < idx ∧ idx - targetLink.recv.ctr ≤ 25000#32 ∧
         (2 ^ 32 ≤ targetLink.recv.ctr.toNat + 2000 ∨
          (targetLink.recv.ctr.toNat + 2000 < 2 ^ 32 ∧ 2 ^ 32 - 2001 < idx.toNat - 1)))) := by
  unfold Chain.recvKey at hp
  by_cases he0 : (epoch == 0#64 && idx == 0#32) = true
  · simp [he0, ChainResult.isPanic] at hp
  · have hne0 : (epoch == 0#64 && idx == 0#32) = false := Bool.eq_false_iff.mpr he0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hp
    rcases heidx : ch.epochIdx epoch with e | epochIndex
    · simp [heidx, ChainResult.ofError, Bind.bind, Except.bind, ChainResult.isPanic,
        ChainError.isPanic] at hp
    · obtain ⟨hlo, hhi, hidx_eq⟩ := crcv_epochIdx_eq hok.hsend_le hok.hlen heidx
      obtain ⟨targetLink, hlink_ok, hrok⟩ := hok.hrecvDir epoch.toNat hlo hhi
      rw [← hidx_eq] at hlink_ok
      let seed := seedAt F authKey secret dir.switch epoch.toNat
      have hseed : seed.length = 32 := length_seedAt F authKey secret dir.switch epoch.toNat
      have hnext32 : targetLink.recv.next.length = 32 := hrok.hnext ▸ length_nextAt F seed hseed _
      obtain ⟨S, hrepr, hS_sub, _⟩ := hrok.hprev
      have hmod36 := histRepr_mod36 hrepr
      refine ⟨hne0, hok.hparams, epochIndex, targetLink, rfl, hlink_ok, hnext32, hmod36,
        hsmall targetLink (List.mem_of_getElem? hlink_ok), ?_⟩
      simp only [heidx, hlink_ok, hok.hparams, ChainResult.ofError, Bind.bind, Except.bind] at hp
      have hp0 := hp; unfold ChainEpochDirection.key at hp
      by_cases hlt : idx < targetLink.recv.ctr
      · simp only [hlt, ↓reduceIte] at hp; unfold KeyHistory.get at hp
        rw [show (targetLink.recv.prev.data.length % KeyHistory.KEY_SIZE != 0) = false by
          simp [KeyHistory.KEY_SIZE, hmod36]] at hp
        dsimp only [Bool.false_eq_true, ↓reduceIte] at hp; rw [dparams_maxOoo] at hp
        by_cases hovf : idx.toNat + (2000#32 : BitVec 32).toNat ≥ 2 ^ 32
        · exact Or.inl ⟨hlt, by change idx.toNat + 2000 ≥ 2 ^ 32 at hovf; omega⟩
        · exfalso; simp only [hovf, ↓reduceIte] at hp
          by_cases htrim : idx + 2000#32 < targetLink.recv.ctr
          · simp [htrim, Bind.bind, Except.bind, ChainResult.isPanic, ChainError.isPanic] at hp
          · simp only [htrim, ↓reduceIte] at hp
            cases hgl : KeyHistory.getLoop targetLink.recv.prev idx (toBEBytes 4 idx) dparams 0 with
            | ok _ => simp [hgl, Bind.bind, Except.bind, Pure.pure, Except.pure,
                ChainResult.isPanic] at hp
            | error e =>
              have hgp := getLoop_isPanic_false targetLink.recv.prev idx (toBEBytes 4 idx) dparams
                targetLink.recv.prev.data.length 0 (Nat.le_refl _)
              simp only [hgl, ChainResult.isPanic] at hgp
              simp only [hgl, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
                ChainResult.isPanic] at hp
              exact absurd hp (by rw [hgp]; decide)
      · simp only [hlt, ↓reduceIte] at hp
        by_cases heq : (idx == targetLink.recv.ctr) = true
        · simp [heq, ChainResult.isPanic, ChainError.isPanic] at hp
        · have hgt : targetLink.recv.ctr < idx := by
            have hne : idx.toNat ≠ targetLink.recv.ctr.toNat :=
              fun h => heq (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
            rw [BitVec.lt_def] at hlt ⊢; omega
          simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte,
            dparams_maxJump] at hp
          by_cases hjump : idx - targetLink.recv.ctr > 25000#32
          · simp [hjump, ChainResult.isPanic, ChainError.isPanic] at hp
          · have hjump_bv : idx - targetLink.recv.ctr ≤ 25000#32 := by
              dsimp only [GT.gt] at hjump; rw [BitVec.lt_def] at hjump; rw [BitVec.le_def]; omega
            refine Or.inr ⟨hgt, hjump_bv, ?_⟩
            by_cases hovf2 : targetLink.recv.ctr.toNat + 2000 ≥ 2 ^ 32
            · exact Or.inl hovf2
            · refine Or.inr ⟨by omega, ?_⟩; by_contra hle_hi
              have hgt_nat : targetLink.recv.ctr.toNat < idx.toNat := BitVec.lt_def.mp hgt
              have hjump_nat : idx.toNat - targetLink.recv.ctr.toNat ≤ 25000 := by
                have h := hjump_bv
                rwa [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_of_lt hgt)] at h
              have hnew : idx.toNat ∉ recvSet epoch.toNat := fun hm => by
                have hsup := Finset.le_sup (f := id) hm
                dsimp only [id] at hsup; rw [← hrok.hctr] at hsup; omega
              obtain ⟨_, hkey_ok, _⟩ := recvDir_key F seed hseed (recvSet epoch.toNat)
                targetLink.recv hrok idx.toNat (by omega) hnew
                (fun _ => by rw [← hrok.hctr]; exact hjump_nat)
                (fun hlt' => by rw [← hrok.hctr] at hlt'; omega) (by omega)
                (by rw [← hrok.hctr]; omega)
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hkey_ok
              simp [hkey_ok, Pure.pure, Except.pure, ChainResult.isPanic] at hp0

/-- Stack requirement for `chainRecvKeyAtom` on reachable panics. -/
@[expose] def chainRecvKeyPanicPoolSN (hs : Nat) : Nat :=
  Nat.max (128 + PANIC_HOOK_STACK) (chainRecvKeyPoolSN hs)

/-- Parameterized-budget AAPCS64 panic contract for `chainRecvKeyAtom` (`Chain::recv_key`). -/
@[expose] def chainRecvKeyPanicPoolSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr : BitVec 64) (ch : Chain)
    (epoch : BitVec 64) (idx : BitVec 32) (abortPre : SepProp) (pa sa pn sln sn : Nat) :
    AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3.truncate 32 = idx ∧
      sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧ (ch.recvKey (spqrHkdfWith F) epoch idx).isPanic = true ∧
      pn ≤ pa ∧ sln ≤ sa⌝ ∗
    ChainOwn block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainRecvKeyPanicPoolSpec

/-- Under `ChainOk` and `RecvSmallTight`, `chainRecvKeyPool{Phys,Slots}` evaluate to their
pooled constants (`12,000,000` B and `1,620` slots). -/
theorem chainRecvKeySmallB_of_chainOk {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
    (epoch : Epoch) (idx : BitVec 32) :
    chainRecvKeySmallB ch = true ∧
      chainRecvKeyPoolPhys ch epoch idx = CHAIN_RECV_KEY_POOL_PHYS ∧
      chainRecvKeyPoolSlots ch epoch idx = CHAIN_RECV_KEY_POOL_SLOTS := by
  have hsb : chainRecvKeySmallB ch = true := by
    unfold chainRecvKeySmallB
    rw [decide_eq_true_iff, hok.hparams, dparams_maxJump, dparams_maxOoo]
    exact ⟨by decide, by decide, hsmall⟩
  exact ⟨hsb, by simp [chainRecvKeyPoolPhys, hsb], by simp [chainRecvKeyPoolSlots, hsb]⟩

/-! ## 2. Pooled `keyAdvanceLoop` Panic Induction & `chain_recv_key_panic_shared{,Once}_ok` -/

section SharedPanicProof
attribute [local irreducible] spqrHkdfWith

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [hpers : SepPersistent ctx] {γ : GName} {heapP : Nat → Nat → SepProp}
  {authKey : List (BitVec 8)} {dir : Direction} {secret : Nat → List (BitVec 8)}
  {sendCtr : Nat → Nat} {recvSet : Nat → Finset Nat}
  (F : ShaCompress) (shaInv : SepProp) (env : SpqrPoolEnv onExit pl ctx γ)
  (gid0 ma0 m0 paFloor saFloor : Nat) (sretPtr selfPtr : BitVec 64) (ch : Chain)
  (epoch : BitVec 64) (idx : BitVec 32) (abortPre : SepProp) (pa sa hs sn : Nat)
  (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
  (hstack : chainRecvKeyPanicPoolSN hs ≤ sn)
  (hpl : SpqrChainPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl)
  (hctx : ctx ⊢ SpqrChainCodeCtx pl) (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Off0Atom pl)
  (hro : ctx ⊢ CliSpqrPanicRoCtx pl) (hcode_cat : ctx ⊢ CodeAtomLoaded sliceConcatAtom pl)
  (hven_cat_shim : pl.veneerAt sliceConcatAtom.id 0x5c = none)
  (hven_cat_alloc : pl.veneerAt sliceConcatAtom.id 0x68 = none)
  (hven_cat_mc0 : pl.veneerAt sliceConcatAtom.id 0xa8 = none)
  (hven_cat_mc1 : pl.veneerAt sliceConcatAtom.id 0xe0 = none)
  (hhkdf : ∀ dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen,
    AbiCallOk onExit (pl.atomAddr hkdfToSliceAtom.id) ctx
      (hkdfToSliceCallSpec F shaInv dqS dqK dqI sPtr kPtr iPtr oPtr salt ikm info okmLen hs))
  (hp : CliPanicLocContracts onExit pl ctx heapP abortPre)

include hpers env hpl hpl_spqr hctx hro_cst32 hro hcode_cat hven_cat_shim hven_cat_alloc
  hven_cat_mc0 hven_cat_mc1 hhkdf hp in
set_option maxHeartbeats 800000 in
private theorem recv_key_advance_panic_loop_pool
    (hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl)
    (spF sretP linkPtr nextPtr : BitVec 64) (paF saF remBaseP remBaseS sb : Nat)
    (rb0 : MachineRegs) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0x30 ≤ 2 ^ 64)
    (hsb_pan : PANIC_HOOK_STACK ≤ sb) (hsb_nki : 176 + (96 + 4880) + hs + 1680 ≤ sb)
    (hsb_re : 112 + 4960 ≤ sb) (hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hnext_bnd : nextPtr.toNat + 32 ≤ 2 ^ 64) (hovf_idx : 2 ^ 32 - 2001 < idx.toNat - 1)
    {post : BitVec 64 → SepProp} :
    ∀ (steps capP : Nat) (prevPtr : BitVec 64) (self : ChainEpochDirection) (rb : MachineRegs),
      self.ctr.toNat + steps = 2 ^ 32 - 2001 → self.next.length = 32 →
      self.prev.data.length + 36 * Nat.min steps 1999 ≤ 151236 →
      self.prev.data.length ≤ capP → capP < 2 ^ 63 → prevPtr ≠ 0#64 →
      prevPtr.toNat + capP ≤ 2 ^ 64 →
      rb.sp = spF → rb.x29 = spF + 0x30#64 → rb.x8.truncate 32 = self.ctr → rb.x19 = sretP →
      rb.x20.truncate 32 = idx → rb.x21 = linkPtr + 0x68#64 → rb.x22 = linkPtr →
      rb.x23 = 2000#64 → rb.x24 = spF + 8#64 → RecvCsPreserved rb0 rb →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x1c0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF sb ∗ ptsToUninit (spF + 8#64) 36 ∗
          ptsTo (linkPtr + 0x40#64) .full (leBytes64 nextPtr ++ leBytes64 32#64) ∗
          ptsTo nextPtr .full self.next ∗
          ptsToU64 (linkPtr + 0x50#64) .full (BitVec.ofNat 64 capP) ∗
          ptsToU64 (linkPtr + 0x58#64) .full prevPtr ∗
          ptsToU64 (linkPtr + 0x60#64) .full (BitVec.ofNat 64 self.prev.data.length) ∗
          ptsToU32 (linkPtr + 0x68#64) .full self.ctr ∗
          (if capP = 0 then emp else ptsTo prevPtr .full self.prev.data ∗
            ptsToUninit (prevPtr + BitVec.ofNat 64 self.prev.data.length)
              (capP - self.prev.data.length) ∗ MallocngBlock γ prevPtr capP) ∗ shaInv ∗
          DeserHeap0 γ pl gid0 ma0 m0 paF saF
            (remBaseP + 384 * (steps + 1) + prevPotPhys 302472 capP)
            (remBaseS + 375 * (steps + 1) + prevPotSlots6400 capP) ∗ abortPre) post := by
  have hraw : ctx ⊢ Spqr.RawVec.SpqrRawVecCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hloc166 := (cliSpqrPanic_loc_contexts hpl_spqr hro).2.2.2.1
  have hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx
      (Entails.trans env.hrt (by unfold Runtime.Spec.RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dq srcBs env.hplR.sym_memcpy)
  have houtPair_bnd : (spF + 8#64).toNat + 36 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 36) (by omega)
  have hctrPtr_bnd : (linkPtr + 0x68#64).toNat + 4 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 104) (n2 := 4) (by omega)
  intro steps; induction steps using Nat.strongRecOn with
  | ind steps ih =>
    intro capP prevPtr self rb hsteps hnext_len hbase hcap_le hcap_lt63 hp_ne hp_bnd
      hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx24 hsimd
    have hven_nki := hpl.ven_recv_nki1
    have hctr_ne : self.ctr ≠ 0xffffffff#32 := ctr_ne_max_of_lt (idx := idx) (by omega)
    let w8Full := rb.x8; let w20Full := rb.x20
    have hw8_tr : w8Full.truncate 32 = self.ctr := hx8
    have hw20_tr : w20Full.truncate 32 = idx := hx20
    have hrb : rb =
        { rb with sp := spF, x29 := spF + 0x30#64, x8 := w8Full, x19 := sretP, x20 := w20Full,
                  x21 := linkPtr + 0x68#64, x22 := linkPtr, x23 := 2000#64, x24 := spF + 8#64 } := by
      cases rb; dsimp only [w8Full, w20Full] at *
      simp only [hsp, hx29, hx19, hx21, hx22, hx23, hx24]
    conv in regsOwn rb => rw [hrb]
    have hls_cont : decide (w20Full.truncate 32 ≤ w8Full.truncate 32 + BitVec.truncate 32 1#64) =
        false := by
      rw [hw20_tr, hw8_tr, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add,
        show (BitVec.truncate 32 1#64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      omega
    sym_steps to 0x1d8
    sym_call (next_key_internal_pool_atom_ok F shaInv env (spF + 8#64) nextPtr (linkPtr + 0x68#64)
      self.next self.ctr gid0 ma0 m0 paF saF
      (remBaseP + 384 * (steps + 1) + prevPotPhys 302472 capP)
      (remBaseS + 375 * (steps + 1) + prevPotSlots6400 capP) hs hpl hctx hro_cst32 hcode_cat
      hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hmemcpy hhkdf)
    sym_open_inv as ⟨_, hnext'_len, houtKey_len⟩; let ctr' := self.ctr + 1#32
    have hctr'_toNat : ctr'.toNat = self.ctr.toNat + 1 := by
      dsimp only [ctr']
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    cases steps with
    | zero =>
      have hven_pan := hpl_spqr.no_ven_recv_panic_166; have hro166_nz := hpl_spqr.ro166_nz
      have hadds_carry :
          decide (4294967296 ≤ (self.ctr + 1#32).toNat + (BitVec.truncate 32 2000#64).toNat) =
            true := by
        rw [decide_eq_true_iff, show (BitVec.truncate 32 2000#64).toNat = 2000 from rfl]
        dsimp only [ctr'] at hctr'_toNat; omega
      sym_steps to 0x4c0
      sym_call (panicConstAddAt_of_loc' (stackNeed := sb)
        (locPtr := pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_166Atom.id)
        hloc166 hsb_pan hp)
      exact reaches_false_of_call
    | succ steps' =>
      let genr8r := spqrHkdfWith F (List.replicate 32 0#8) self.next
        (toBEBytes 4 ctr' ++ chainNextInfo) 64
      let next' := genr8r.take 32; let outKey := (genr8r.drop 32).take 32
      change outKey.length = 32 at houtKey_len
      rw [show remBaseP + 384 * (steps' + 1 + 1) + prevPotPhys 302472 capP - 384 =
            remBaseP + 384 * (steps' + 1) + prevPotPhys 302472 capP by omega,
          show remBaseS + 375 * (steps' + 1 + 1) + prevPotSlots6400 capP - 375 =
            remBaseS + 375 * (steps' + 1) + prevPotSlots6400 capP by omega]
      have hadds_no_carry :
          decide (4294967296 ≤ (self.ctr + 1#32).toNat + (BitVec.truncate 32 2000#64).toNat) =
            false := by
        rw [decide_eq_false_iff_not, show (BitVec.truncate 32 2000#64).toNat = 2000 from rfl]
        dsimp only [ctr'] at hctr'_toNat; omega
      sym_steps to 0x1ec
      by_cases hkeep : idx ≤ ctr' + 2000#32
      · have hkeep_nat : idx.toNat ≤ ctr'.toNat + 2000 := by
          rw [BitVec.le_def, BitVec.toNat_add, show (2000#32 : BitVec 32).toNat = 2000 from rfl,
            Nat.mod_eq_of_lt (by omega)] at hkeep
          exact hkeep
        rw [show Nat.min (steps' + 1) 1999 = steps' + 1 from Nat.min_eq_left (by omega)] at hbase
        have hlen_36 : self.prev.data.length + 36 ≤ 151236 := by omega
        have hlo_false :
            decide (self.ctr + 1#32 + BitVec.truncate 32 2000#64 < w20Full.truncate 32) = false := by
          rw [hw20_tr, decide_eq_false_iff_not, BitVec.lt_def,
            show BitVec.truncate 32 2000#64 = 2000#32 from rfl]
          change ¬ ((ctr' + 2000#32).toNat < idx.toNat); rw [BitVec.le_def] at hkeep; omega
        sym_steps to 0x1f0; sym_bind_regs rb1f0
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (recv_prev_reserve4_pool env hpl hpl.rawVec hctx hraw hcode spF sretP linkPtr prevPtr
            gid0 ma0 m0 paF saF (remBaseP + 384 * (steps' + 1)) (remBaseS + 375 * (steps' + 1))
            capP 151236 302472 sb self.prev.data ctr' idx 2000#32 rb0 rb1f0
            hsp_al hsp_bnd hsb_re hlink_bnd hcap_le hcap_lt63 hp_ne hp_bnd hlen_36 (by decide) rfl
            rfl rfl rfl hw20_tr rfl rfl rfl rfl (by by_recv_cs)) ?_
        sym_open_inv as ⟨cap1, prevPtr1, rb208, hcap1_ge4, hcap1_lt63, hp1_ne, hp1_bnd,
          hsp1, hx29_1, hx1_1, hx10_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1,
          hsimd1⟩
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (recv_prev_write4_reserve32_pool env hpl hpl.rawVec hctx hraw hcode spF sretP linkPtr
            prevPtr1 gid0 ma0 m0 paF saF (remBaseP + 384 * (steps' + 1))
            (remBaseS + 375 * (steps' + 1)) cap1 151236 302472 sb self.prev.data ctr' idx 2000#32
            rb0 rb208 hsp_al hsb_re hlink_bnd hcap1_ge4 hcap1_lt63 hp1_ne hp1_bnd hlen_36
            (by decide) rfl hsp1 hx29_1 hx1_1 hx10_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
            hx25_1 hsimd1) ?_
        sym_open_inv as ⟨cap2, prevPtr2, rb198, hcap2_ge36, hcap2_lt63, hp2_ne, hp2_bnd,
          hsp2, hx29_2, hx8_2, hx9_2, hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hsimd2⟩
        refine reaches_bind_framed
          (by dsimp only [SpqrPoolEnv.mGib2_block]; sep_frame; exact Entails.rfl)
          (recv_prev_write32 env.mGib2 hcode spF sretP linkPtr prevPtr2 cap2 self.prev.data outKey
            ctr' idx 2000#32 rb0 rb198 hsp_al hsp_bnd hlink_bnd hcap2_ge36 hcap2_lt63 hp2_bnd
            houtKey_len (by omega) hsp2 hx29_2 hx8_2 hx9_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2
            hx24_2 hsimd2) ?_
        sym_open_inv as ⟨rb1c0, hsp3, hx29_3, hx8_3, hx19_3, hx20_3, hx21_3, hx22_3, hx23_3, hx24_3,
          hsimd3⟩
        have hadd_len :
            (self.prev.data ++ toBEBytes 4 ctr' ++ outKey).length = self.prev.data.length + 36 := by
          rw [List.length_append, List.length_append, length_toBEBytes, houtKey_len]
        refine Reaches.mono_pre
          (by simp only [show cap2 ≠ 0 by omega, ite_false, SpqrPoolEnv.mGib2_block]
              rw [hadd_len]; sep_cancel)
          (ih steps' (Nat.lt_succ_self _) cap2 prevPtr2
            { ctr := ctr', next := next', prev := ⟨self.prev.data ++ toBEBytes 4 ctr' ++ outKey⟩ }
            rb1c0 (by dsimp only; omega) hnext'_len
            (by dsimp only; rw [hadd_len, show Nat.min steps' 1999 = steps' from
              Nat.min_eq_left (by omega)]; omega)
            (by dsimp only; rw [hadd_len]; exact hcap2_ge36) hcap2_lt63 hp2_ne hp2_bnd
            hsp3 hx29_3 hx8_3 hx19_3 hx20_3 hx21_3 hx22_3 (by simpa using hx23_3) hx24_3 hsimd3)
      · have hlo_true :
            decide (self.ctr + 1#32 + BitVec.truncate 32 2000#64 < w20Full.truncate 32) = true := by
          rw [hw20_tr, decide_eq_true_iff, BitVec.lt_def,
            show BitVec.truncate 32 2000#64 = 2000#32 from rfl]
          change (ctr' + 2000#32).toNat < idx.toNat; rw [BitVec.le_def] at hkeep; omega
        have hcmn_false : (self.ctr + 1#32 + BitVec.truncate 32 1#64 == 0#32) = false :=
          add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := idx)
            (by dsimp only [ctr'] at hctr'_toNat; omega))
        sym_steps to 0x1c0
        refine reaches_forget_ptsTo (spF + 8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (spF + 12#64) 32 (by sep_frame; exact Entails.rfl) houtKey_len ?_
        refine reaches_merge_uninit (spF + 8#64) 4 32 (by decide)
          (by rw [show spF + 8#64 + BitVec.ofNat 64 4 = spF + 12#64 from addr_add_nat_add spF 8 4]
              sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rb1c0
        exact Reaches.mono_pre (by sep_cancel)
          (ih steps' (Nat.lt_succ_self _) capP prevPtr
            { ctr := ctr', next := next', prev := self.prev } rb1c0
            (by dsimp only; omega) hnext'_len
            (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 36
              (by simp only [Nat.min_def]; split <;> split <;> omega)) _) hbase)
            hcap_le hcap_lt63 hp_ne hp_bnd rfl rfl (by dsimp only [rb1c0, ctr']; simp) rfl
            hw20_tr rfl rfl rfl rfl (by by_recv_cs))

include hpers hok hsmall hstack hpl hpl_spqr hctx hro_cst32 hro hcode_cat hven_cat_shim
  hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hhkdf hp

set_option maxHeartbeats 1200000 in
/-- Pooled location-aware `AbiCallOk` panic contract (`12,000,000` B / `1,620` slots) for
`chainRecvKeyAtom` (`Chain::recv_key`) on `mSharedSha` under `ChainOk` and `RecvSmallTight`. -/
theorem chain_recv_key_panic_shared_ok :
    let m := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeyPanicPoolSpec F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx abortPre
        pa sa CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS sn) := by
  intro m
  have hcode : ctx ⊢ CodeAtomLoaded chainRecvKeyAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hlocs := cliSpqrPanic_loc_contexts hpl_spqr hro
  have hsn_pan : 128 + PANIC_HOOK_STACK ≤ sn := Nat.le_trans (Nat.le_max_left _ _) hstack
  have hsn_pool : chainRecvKeyPoolSN hs ≤ sn := Nat.le_trans (Nat.le_max_right _ _) hstack
  have hsn_ge128 : 128 ≤ sn := by dsimp only [chainRecvKeyPoolSN] at hsn_pool; omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [chainRecvKeyPanicPoolSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3_tr, hsret_bnd, hpan, hpa, hsa⟩; subst hx0 hx1 hx2
  obtain ⟨hne0, hparams, epochIndex, targetLink, hepoch_ok, hlink_ok,
    hnext_len, hmod36, hprev_79236, hcases⟩ := recvKey_panic_cases_of_chainOk hok hsmall hpan
  have hmaxOoo : ch.params.maxOooKeysOrDefault = 2000#32 := by rw [hparams]; exact dparams_maxOoo
  have hmaxJump : ch.params.maxJumpOrDefault = 25000#32 := by rw [hparams]; exact dparams_maxJump
  sym_stack_alloc 128; let spF := rb0.sp - 128#64; have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 128 := by
    dsimp only [spF]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ rb0.sp.toNat; omega)]; rfl
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_bnd48 : spF.toNat + 0x30 ≤ 2 ^ 64 := by omega
  sym_steps to 0x24
  conv in regsOwn _ =>
    simp (config := { failIfUnchanged := false }) only [hx3_tr,
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 idx) =
        BitVec.zeroExtend 64 idx by simp]
  have h40 : ∀ (rb : MachineRegs),
      rb.sp = spF → rb.x29 = spF + 0x30#64 → rb.x1 = rb0.x1 → rb.x2 = rb0.x2 →
      rb.x19 = rb0.x0 → rb.x20.truncate 32 = idx → RecvCsPreserved rb0 rb →
      Reaches onExit (pl.atomAddr chainRecvKeyAtom.id + 0x40#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF (sn - 128) ∗ ptsToUninit spF 48 ∗
          ChainOwn (MallocngBlock γ) rb0.x1 .full ch ∗ ptsToUninit rb0.x0 0x20 ∗
          m.Heap pa sa ∗ abortPre)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp sn ∗ ⌜False⌝) := by
    intro rb hsp hx29 hx1 hx2 hx19 hx20 hcs
    let w20Full := rb.x20; have hw20_tr : w20Full.truncate 32 = idx := hx20
    have hrb : rb = { rb with sp := spF, x29 := spF + 0x30#64, x1 := rb0.x1, x2 := rb0.x2,
                              x19 := rb0.x0, x20 := w20Full } := by
      cases rb; dsimp only [spF, w20Full] at *; simp only [hsp, hx29, hx1, hx2, hx19]
    conv in regsOwn rb => rw [hrb]
    obtain ⟨hng_cur, hback_lt, hepoch_eq, hidx_lt⟩ := epochIdx_ok_bounds hepoch_ok
    have hle_cur : rb0.x2 ≤ ch.currentEpoch := by
      dsimp only [GT.gt] at hng_cur; rw [BitVec.lt_def] at hng_cur; rw [BitVec.le_def]; omega
    have hblo48 : decide (ch.currentEpoch < rb0.x2) = false := decide_eq_false hng_cur
    sym_open_inv [ChainOwn] as ⟨padSelf, hself_bnd, hpadSelf⟩
    rw [vecDequeChainEpochOwn_eq_exists_cap]; sym_open_inv as ⟨cap⟩
    rw [vecDequeWithCap_eq_exists_at]; sym_open_inv as ⟨head, bufPtr⟩
    obtain ⟨Body, hBody_eq, hvd_eq, _⟩ :=
      unpack_vecDequeAt (MallocngBlock γ) rb0.x1 bufPtr cap head ch.links
    rw [hvd_eq]; sym_open_inv as ⟨hhdr_bnd, hlen_le, hcap_lt63, _, hhd_pos, hbuf_ne, hbuf_al,
      hbuf_bnd⟩
    have hbhs54 : decide (BitVec.ofNat 64 ch.links.length ≤ ch.currentEpoch - rb0.x2) = false := by
      rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hhd_lt : head < cap := hhd_pos (by omega)
    have hidx_lt_cap : epochIndex < cap := Nat.lt_of_lt_of_le hidx_lt hlen_le
    have hblo60 :
        decide ((BitVec.ofNat 64 ch.links.length).toNat +
          (~~~(ch.currentEpoch - rb0.x2)).toNat < 18446744073709551616) = false := by
      rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_not]
      omega
    rw [hBody_eq]; dsimp only [VecDequeBody]
    obtain ⟨_, Rfocus, hex_focus, _⟩ := vecDequeAt_focus_nth (MallocngBlock γ) rb0.x1 bufPtr cap
      head epochIndex ch.links hhdr_bnd hlen_le hcap_lt63 hhd_lt hbuf_ne hbuf_al hbuf_bnd hlink_ok
    sep_rw [hex_focus]
    let linkIdx := if head + epochIndex < cap then head + epochIndex else head + epochIndex - cap
    let linkPtr := bufPtr + BitVec.ofNat 64 (linkIdx * 112)
    have hlink_bnd : linkPtr.toNat + 0x70 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := linkIdx * 112) (n2 := 112) (by omega)
    dsimp only [ChainEpochOwn]
    conv in ChainEpochDirOwn _ (linkPtr + 0x38#64) _ _ => unfold ChainEpochDirOwn
    rw [show linkPtr + 0x38#64 + 0x18#64 = linkPtr + 0x50#64 from addr_add_nat_add linkPtr 56 24,
      show linkPtr + 0x38#64 + 0x30#64 = linkPtr + 0x68#64 from addr_add_nat_add linkPtr 56 48,
      show linkPtr + 0x38#64 + 0x34#64 = linkPtr + 0x6c#64 from addr_add_nat_add linkPtr 56 52]
    conv in SpqrByteVecOwn _ (linkPtr + 0x50#64) _ _ => unfold SpqrByteVecOwn
    sym_open_inv as ⟨padR, capP, prevPtr, _, _, hpadR, _, hprev_le, hcapP_lt63, hprev_ne, hprev_bnd⟩
    rw [show linkPtr + 0x50#64 + 8#64 = linkPtr + 0x58#64 from addr_add_nat_add linkPtr 80 8,
      show linkPtr + 0x50#64 + 16#64 = linkPtr + 0x60#64 from addr_add_nat_add linkPtr 80 16]
    simp only [↓reduceIte]
    refine reaches_join_ptsTo (rb0.x1 + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head))
      (by simp)
      (by rw [show rb0.x1 + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = rb0.x1 + 0x10#64 from
            addr_add_nat_add rb0.x1 8 8]
          sep_frame; exact Entails.rfl) ?_
    obtain ⟨_, hcsel_madd⟩ := csel_slotIdx_madd (bufPtr := bufPtr) hhd_lt hidx_lt_cap hcap_lt63
    sym_steps to 0x64
    conv in regsOwn _ => rw [mvn_add_epochIdx hle_cur hback_lt (by omega), ← hepoch_eq]
    sym_steps to 0x88
    refine reaches_split_ptsTo (rb0.x1 + 8#64) (leBytes64 bufPtr) (leBytes64 (BitVec.ofNat 64 head))
      (by simp) (by sep_frame; exact Entails.rfl) ?_
    rw [show rb0.x1 + 8#64 + BitVec.ofNat 64 (leBytes64 bufPtr).length = rb0.x1 + 0x10#64 from
      addr_add_nat_add rb0.x1 8 8]
    have hx22_link : bufPtr + ((BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex) -
        (if decide (BitVec.ofNat 64 head + BitVec.ofNat 64 epochIndex < BitVec.ofNat 64 cap) = true
          then 0#64 else BitVec.ofNat 64 cap)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = linkPtr := by
      change bufPtr + (_ - (if _ = true then _ else _)) * 112#64 = _
      rw [show ∀ (b : Bool) (x y : BitVec 64), (if b = true then x else y) = cond b x y by
        intro b x y; cases b <;> rfl]
      exact hcsel_madd
    conv in regsOwn _ => rw [hx22_link]
    sym_steps to 0x9c
    have hx9_norm : (BitVec.zeroExtend 64 (BitVec.truncate 32
          (if decide (targetLink.recv.ctr ≤ BitVec.truncate 32 w20Full) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32
              (if decide (BitVec.truncate 32 w20Full ≤ targetLink.recv.ctr) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))
          else 18446744073709551615#64)) &&& 1095216660735#64) =
        BitVec.zeroExtend 64 ((if decide (targetLink.recv.ctr ≤ idx) = true then
          if decide (targetLink.recv.ctr < idx) = true then 1#32 else 0#32
          else ~~~0#32) &&& 0xff#32) := by
      rw [hw20_tr]; by_cases h1 : targetLink.recv.ctr ≤ idx
      · by_cases h2 : idx ≤ targetLink.recv.ctr
        · simp only [decide_eq_true h1, decide_eq_true h2,
            decide_eq_false (by rw [BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega :
              ¬ targetLink.recv.ctr < idx), ↓reduceIte, Bool.false_eq_true]; rfl
        · simp only [decide_eq_true h1, decide_eq_false h2,
            decide_eq_true (by rw [BitVec.lt_def]; rw [BitVec.le_def] at h1 h2; omega :
              targetLink.recv.ctr < idx), ↓reduceIte, Bool.false_eq_true]; rfl
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]; rfl
    conv in regsOwn _ => rw [hx9_norm]
    obtain ⟨_, _, hcmp_gt⟩ := ord_cmp_u32_flags idx targetLink.recv.ctr
    rcases hcases with ⟨hlt_ctr, hovf1⟩ | ⟨hgt_ctr, hjump_le, h23⟩
    · have hven_155 := hpl_spqr.no_ven_recv_panic_155; have hro155_nz := hpl_spqr.ro155_nz
      have hw9_ff : ((if decide (targetLink.recv.ctr ≤ idx) = true then
            if decide (targetLink.recv.ctr < idx) = true then 1#32 else 0#32
            else ~~~0#32) &&& 0xff#32) = 0xff#32 := by
        rw [show decide (targetLink.recv.ctr ≤ idx) = false by
          rw [decide_eq_false_iff_not, BitVec.le_def]; rw [BitVec.lt_def] at hlt_ctr; omega]
        simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      conv in regsOwn _ => rw [hw9_ff]
      sym_steps to 0x114
      refine reaches_split_uninit spF 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_split_uninit (spF + 8#64) 8 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [show spF + 8#64 + BitVec.ofNat 64 8 = spF + 0x10#64 from addr_add_nat_add spF 8 8]
      sym_steps to 0x138
      conv in regsOwn _ =>
        rw [bv_umulh_div36_mul36_eq (by omega : targetLink.recv.prev.data.length < 2 ^ 63),
          show (targetLink.recv.prev.data.length / 36) * 36 = targetLink.recv.prev.data.length by
            omega]
      have hbne_140 :
          (BitVec.ofNat 64 targetLink.recv.prev.data.length -
            BitVec.ofNat 64 targetLink.recv.prev.data.length != 0#64) = false := by
        rw [BitVec.sub_self]; rfl
      sym_steps to 0x154
      conv in regsOwn _ =>
        simp (config := { failIfUnchanged := false }) only [tr32_ze64, hw20_tr]
        rw [csel64_maxOoo_eq, hmaxOoo]
        simp (config := { failIfUnchanged := false }) only [tr32_ze64]
      have hbhs_ovf : decide (4294967296 ≤ 2000 + idx.toNat) = true := decide_eq_true hovf1
      sym_steps to 0x4d8
      sym_call (panicConstAddAt_of_loc' (stackNeed := sn - 128)
        (locPtr := pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_155Atom.id)
        hlocs.1 (by omega) hp)
      exact reaches_false_of_call
    · conv in regsOwn _ => rw [hcmp_gt hgt_ctr]
      sym_steps to 0xac
      have hctr_lt_idx : targetLink.recv.ctr.toNat < idx.toNat := BitVec.lt_def.mp hgt_ctr
      have hblo_ac : decide (w20Full.truncate 32 < targetLink.recv.ctr) = false := by
        rw [hw20_tr, decide_eq_false_iff_not, BitVec.lt_def]; omega
      sym_steps to 0xc4
      conv in regsOwn _ =>
        simp (config := { failIfUnchanged := false }) only [tr32_ze64, hw20_tr]
        rw [csel64_maxJump_eq, hmaxJump]
        simp (config := { failIfUnchanged := false }) only [tr32_ze64]
      have hbls_jump : decide (idx - targetLink.recv.ctr ≤ BitVec.truncate 32 25000#64) = true :=
        decide_eq_true hjump_le
      sym_steps to 0x174
      conv in regsOwn _ =>
        rw [csel64_maxOoo_eq, hmaxOoo]
        simp (config := { failIfUnchanged := false }) only [tr32_ze64]
      rcases h23 with hovf2 | ⟨hno_ovf2, hovf3⟩
      · have hven_164 := hpl_spqr.no_ven_recv_panic_164; have hro164_nz := hpl_spqr.ro164_nz
        have hbhs_ovf2 :
            decide (4294967296 ≤ targetLink.recv.ctr.toNat +
              (BitVec.truncate 32 2000#64).toNat) = true := by
          rw [decide_eq_true_iff, show (BitVec.truncate 32 2000#64).toNat = 2000 from rfl]
          exact hovf2
        sym_steps to 0x4f0
        sym_call (panicConstAddAt_of_loc' (stackNeed := sn - 128)
          (locPtr := pl.atomAddr Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_164Atom.id)
          hlocs.2.2.1 (by omega) hp)
        exact reaches_false_of_call
      · have hjump_nat : idx.toNat - targetLink.recv.ctr.toNat ≤ 25000 := by
          have hsub : (idx - targetLink.recv.ctr).toNat = idx.toNat - targetLink.recv.ctr.toNat :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hctr_lt_idx))
          rw [BitVec.le_def, hsub, show (25000#32 : BitVec 32).toNat = 25000 from rfl] at hjump_le
          exact hjump_le
        conv in SpqrByteVecOwn _ (linkPtr + 0x38#64) _ _ => unfold SpqrByteVecOwn
        sym_open_inv as ⟨capN, nextPtr, _, hcN_le, _, _, hnext_cap_bnd⟩
        rw [spqrByteVec_body_eq (MallocngBlock γ) hcN_le, hnext_len,
          show linkPtr + 0x38#64 + 8#64 = linkPtr + 0x40#64 from addr_add_nat_add linkPtr 56 8,
          show linkPtr + 0x38#64 + 16#64 = linkPtr + 0x48#64 from addr_add_nat_add linkPtr 56 16,
          show BitVec.ofNat 64 32 = 32#64 from rfl]
        refine reaches_join_ptsTo (linkPtr + 0x40#64) (leBytes64 nextPtr) (leBytes64 32#64)
          (by simp)
          (by rw [show linkPtr + 0x40#64 + BitVec.ofNat 64 (leBytes64 nextPtr).length =
                linkPtr + 0x48#64 from addr_add_nat_add linkPtr 64 8]
              sep_frame; exact Entails.rfl) ?_
        refine reaches_split_uninit spF 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_split_uninit (spF + 8#64) 36 4 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        rw [show spF + 8#64 + BitVec.ofNat 64 36 = spF + 44#64 from addr_add_nat_add spF 8 36]
        have hbhs_ovf2 :
            decide (4294967296 ≤ targetLink.recv.ctr.toNat +
              (BitVec.truncate 32 2000#64).toNat) = false := by
          rw [decide_eq_false_iff_not, show (BitVec.truncate 32 2000#64).toNat = 2000 from rfl]
          omega
        have hcmn_ctr : (targetLink.recv.ctr + BitVec.truncate 32 1#64 == 0#32) = false :=
          add_one_32_beq_zero_false (ctr_ne_max_of_lt (idx := idx) hctr_lt_idx)
        let steps := (2 ^ 32 - 2001) - targetLink.recv.ctr.toNat
        have hpotP := prevPotPhys_le 302472 capP
        have hpotS := prevPotSlots6400_le capP
        have hneedP : 384 * (steps + 1) + prevPotPhys 302472 capP ≤ CHAIN_RECV_KEY_POOL_PHYS := by
          dsimp only [CHAIN_RECV_KEY_POOL_PHYS] at hpotP ⊢; omega
        have hneedS :
            375 * (steps + 1) + prevPotSlots6400 capP ≤ 6400 * CHAIN_RECV_KEY_POOL_SLOTS := by
          dsimp only [CHAIN_RECV_KEY_POOL_SLOTS] at hpotS ⊢; omega
        let remBaseP := CHAIN_RECV_KEY_POOL_PHYS - (384 * (steps + 1) + prevPotPhys 302472 capP)
        let remBaseS :=
          6400 * CHAIN_RECV_KEY_POOL_SLOTS - (375 * (steps + 1) + prevPotSlots6400 capP)
        let paFloor' := paFloor + (pa - CHAIN_RECV_KEY_POOL_PHYS)
        let saFloor' := saFloor + (sa - CHAIN_RECV_KEY_POOL_SLOTS)
        have henter : m.Heap pa sa ⊢ shaInv ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor' saFloor'
            (remBaseP + 384 * (steps + 1) + prevPotPhys 302472 capP)
            (remBaseS + 375 * (steps + 1) + prevPotSlots6400 capP) := by
          dsimp only [m, mSharedSha_heap]
          rw [show remBaseP + 384 * (steps + 1) + prevPotPhys 302472 capP =
                CHAIN_RECV_KEY_POOL_PHYS by dsimp only [remBaseP]; omega,
              show remBaseS + 375 * (steps + 1) + prevPotSlots6400 capP =
                6400 * CHAIN_RECV_KEY_POOL_SLOTS by dsimp only [remBaseS]; omega]
          exact Entails.trans
            (AtomSep.sepConj_mono_left shaInv (sharedPool_to_deserHeap0 env hpa hsa))
            (by sep_perm)
        sep_rw [henter]
        have hmin_steps : Nat.min steps 1999 ≤ 1999 := Nat.min_le_right _ _
        let hadv := recv_key_advance_panic_loop_pool
          (post := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp sn ∗ ⌜False⌝)
          F shaInv env gid0 ma0 m0 idx abortPre hs hpl hpl_spqr hctx hro_cst32 hro hcode_cat
          hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hhkdf hp hcode
          spF rb0.x0 linkPtr nextPtr paFloor' saFloor' remBaseP remBaseS (sn - 128) rb0
          hspF_al hspF_bnd48 (by omega)
          (by dsimp only [chainRecvKeyPoolSN] at hsn_pool; omega)
          (by dsimp only [chainRecvKeyPoolSN] at hsn_pool; omega)
          hlink_bnd (by omega) hovf3 steps capP prevPtr
        by_cases hclear : targetLink.recv.ctr + 2000#32 < idx
        · have hbls_clr :
              decide (w20Full.truncate 32 ≤ targetLink.recv.ctr + BitVec.truncate 32 2000#64) =
                false := by
            rw [hw20_tr, show BitVec.truncate 32 2000#64 = 2000#32 from rfl,
              decide_eq_false_iff_not, BitVec.le_def]
            rw [BitVec.lt_def] at hclear; omega
          sym_steps to 0x1c0; sym_bind_regs rb1c0
          have hgoal := hadv { targetLink.recv with prev := ⟨[]⟩ } rb1c0 (by dsimp only; omega)
            hnext_len (by dsimp only [List.length_nil]; omega) (by simp) hcapP_lt63 hprev_ne
            hprev_bnd rfl rfl (by dsimp only [rb1c0]; exact tr32_ze64 _) rfl hw20_tr rfl rfl rfl
            rfl (by by_recv_cs)
          by_cases hcP0 : capP = 0
          · exact Reaches.mono_pre
              (by dsimp only [List.length_nil]; simp only [hcP0, ↓reduceIte]; sep_frame) hgoal
          · simp only [hcP0, ↓reduceIte]
            refine reaches_forget_ptsTo prevPtr targetLink.recv.prev.data.length
              (by sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_merge_uninit prevPtr targetLink.recv.prev.data.length
              (capP - targetLink.recv.prev.data.length) (by omega)
              (by sep_frame; exact Entails.rfl) ?_
            rw [Nat.add_sub_of_le hprev_le]
            exact Reaches.mono_pre
              (by dsimp only [List.length_nil]
                  simp only [hcP0, ↓reduceIte, AtomSep.ptsTo_nil, BitVec.add_zero, Nat.sub_zero,
                    AtomSep.emp_sepConj]; sep_frame) hgoal
        · have hbls_clr :
              decide (w20Full.truncate 32 ≤ targetLink.recv.ctr + BitVec.truncate 32 2000#64) =
                true := by
            rw [hw20_tr, show BitVec.truncate 32 2000#64 = 2000#32 from rfl, decide_eq_true_iff,
              BitVec.le_def]
            rw [BitVec.lt_def] at hclear; omega
          sym_steps to 0x1c0; sym_bind_regs rb1c0
          exact Reaches.mono_pre (by sep_frame)
            (hadv targetLink.recv rb1c0 (by omega) hnext_len (by omega) hprev_le hcapP_lt63
              hprev_ne hprev_bnd rfl rfl (by dsimp only [rb1c0]; exact tr32_ze64 _) rfl hw20_tr
              rfl rfl rfl rfl (by by_recv_cs))
  by_cases hex2_0 : rb0.x2 = 0#64
  · have hcbnz_w20 : (idx != 0#32) = true := bne_iff_ne.mpr fun hz => by simp [hex2_0, hz] at hne0
    conv in regsOwn _ => rw [hex2_0]
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_frame)
      (h40 rb40 rfl rfl rfl (by dsimp only [rb40]; exact hex2_0.symm) rfl
        (by dsimp only [rb40]; simp) (CalleeSavedPreserved.refl rb0))
  · have hcbnz_x2 : (rb0.x2 != 0#64) = true := bne_iff_ne.mpr hex2_0
    sym_steps to 0x40; sym_bind_regs rb40
    exact Reaches.mono_pre (by sep_frame)
      (h40 rb40 rfl rfl rfl rfl rfl (by dsimp only [rb40]; simp) (CalleeSavedPreserved.refl rb0))

/-- Pooled location-aware `AbiCallOk` panic contract (`12,000,000` B / `1,620` slots) for
`chainRecvKeyAtom` (`Chain::recv_key`) on `mSharedOnce`. -/
theorem chain_recv_key_panic_sharedOnce_ok :
    let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeyPanicPoolSpec F m.Heap (MallocngBlock γ) sretPtr selfPtr ch epoch idx abortPre
        pa sa CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS sn) :=
  abiCallOk_frame_conseq (Spqr.Gf16Accel.SpqrOnceStorageInv pl)
    (chain_recv_key_panic_shared_ok F shaInv env gid0 ma0 m0 paFloor saFloor sretPtr selfPtr ch
      epoch idx abortPre pa sa hs sn hok hsmall hstack hpl hpl_spqr hctx hro_cst32 hro hcode_cat
      hven_cat_shim hven_cat_alloc hven_cat_mc0 hven_cat_mc1 hhkdf hp)
    (Nat.le_refl _)
    (fun _ => by dsimp only [chainRecvKeyPanicPoolSpec, mSharedOnce_heap, mSharedSha_heap]; sep_perm)
    (fun _ _ => by dsimp only [chainRecvKeyPanicPoolSpec]; exact AtomSep.sepConj_elim_left _ _)

end SharedPanicProof

end LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool
