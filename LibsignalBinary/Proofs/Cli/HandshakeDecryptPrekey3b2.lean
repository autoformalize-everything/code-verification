/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import GeneratedLean.CliAtoms

/-!
# `message_decrypt_prekey` Stage B Store Tail Part 2 (`Cli.HandshakeDecryptPrekey3b2`)

Proves `mdp_kpk_opk_from_02fc` (`+0x02fc -> +0x03c0` on `Ok`, or `-> +0x0540 -> +0x3558` when
`mark_kyber_pre_key_used` returns `Err`) and re-exports `HandshakeDecryptPrekey3b2a` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk
  Reaches StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_mono_left sepConj_elim_right
  pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own
  ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes PreKeySignalMessageOwn
  PollReadyUnitResultOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  removePreKeyFutVtAtom markKyberPreKeyUsedFutVtAtom
  dirUpsert DirValidRead dirGetOpt baseKeysSuffixBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes evalMarkKyberUsed)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  removePreKeySpec boxed16IdTraitSpec removePreKeyPollSpec
  markKyberPreKeyUsedSpec markKyberPreKeyUsedPollSpec
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  removePreKeyPollSpec_frameX16 removePreKeyPollSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (leBytes128_word128_exact
  split_ptsTo_word128 reaches_blr_call relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq
  simdV10To15Eq_step boxedFut16Id_to_raw boxedFut32MarkKyber_to_raw
  vt_slot_remove_opk vt_slot_mark_kpk)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  HasCtx reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt split_ptsTo_word32
  reaches_with_mdpSub forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock uninit_merge
  reaches_forget_at reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (MdpPkoValid)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (mdpWin0060Atom mdpWin025cAtom
  mdpWin0538Atom mdpWin0060Atom_ok mdpWin025cAtom_ok mdpWin0538Atom_ok
  regs_eq_of_fields neg3_add3_ne_zero neg2_add2_ne_zero
  MdpFutDropSite mdp_fut_drop_025c mdp_store_err_free_pt_0544)

attribute [local simp]
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  removePreKeyPollSpec_frameX16 removePreKeyPollSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

private theorem reaches_pers_extract_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P Q : SepProp} [SepPersistent ctx] [hd : HasCtx ctx P] {post : BitVec 64 → SepProp}
    (hq : ctx ⊢ Q) (hk : Reaches onExit pc (Q ∗ P) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_left P hq)) hk

private theorem u128_pko_eq_4_u32 (p : BitVec 64) {pko20 : List (BitVec 8)} (h : pko20.length = 20) :
    ptsToU128 p .full (word128OfBytesLE pko20 0) =
      (ptsToU32 p .full (word32OfBytesLE pko20 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (pko20.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (pko20.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (pko20.drop 12) 0)) := by
  have h1 : ptsTo p .full (pko20.take 16) = ptsToU128 p .full (word128OfBytesLE pko20 0) := by
    have ht16 : (pko20.take 16).length = 16 := by simp [h]
    dsimp only [ptsToU128]
    have hw128 : word128OfBytesLE (pko20.take 16) 0 = word128OfBytesLE pko20 0 := by
      have e1 := leBytes128_word128_exact ht16
      have e2 : leBytes128 (word128OfBytesLE pko20 0) = pko20.take 16 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using
        congrArg (fun l => word128OfBytesLE l 0) (e1.trans e2.symm)
    rw [← hw128, leBytes128_word128_exact ht16]
  have h2 : ptsTo p .full (pko20.take 16) =
      (ptsToU32 p .full (word32OfBytesLE pko20 0) ∗
        ptsToU32 (p + 4#64) .full (word32OfBytesLE (pko20.drop 4) 0) ∗
        ptsToU32 (p + 8#64) .full (word32OfBytesLE (pko20.drop 8) 0) ∗
        ptsToU32 (p + 12#64) .full (word32OfBytesLE (pko20.drop 12) 0)) := by
    have hw (k : Nat) (hk : k + 4 ≤ 16) :
        word32OfBytesLE ((pko20.take 16).drop k) 0 = word32OfBytesLE (pko20.drop k) 0 := by
      have heq_take : ((pko20.take 16).drop k).take 4 = (pko20.drop k).take 4 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have e1 : leBytes32 (word32OfBytesLE ((pko20.take 16).drop k) 0) =
          ((pko20.take 16).drop k).take 4 := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
      have e2 : leBytes32 (word32OfBytesLE (pko20.drop k) 0) = (pko20.drop k).take 4 := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [h]; omega), List.drop_zero]
      simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using
        congrArg (fun l => word32OfBytesLE l 0) (e1.trans (heq_take.trans e2.symm))
    rw [split_ptsTo_word32 p (n := 12) (by simp [h]),
        split_ptsTo_word32 (p + 4#64) (n := 8) (by simp [h]),
        split_ptsTo_word32 ((p + 4#64) + 4#64) (n := 4) (by simp [h]),
        split_ptsTo_word32 (((p + 4#64) + 4#64) + 4#64) (n := 0) (by simp [h])]
    have hnil : List.drop 4 (List.drop 4 (List.drop 4 (List.drop 4 (pko20.take 16)))) = [] := by simp
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    rw [show word32OfBytesLE (pko20.take 16) 0 = word32OfBytesLE ((pko20.take 16).drop 0) 0 from rfl,
        hw 0 (by decide), hw 4 (by decide), hw 8 (by decide), hw 12 (by decide), List.drop_zero]
  exact h1.symm.trans h2

/-! ## 1. `mark_kyber_pre_key_used` & `remove_pre_key` (`+0x02fc -> +0x03c0` / `+0x3558`) -/

set_option maxHeartbeats 400000 in
/-- Steps `+0x02fc -> +0x03c0` when `kyberUsedOpt = none` or `evalMarkKyberUsed` returns `ok = true`
(running `remove_pre_key` when `opkUsedOpt = some opkId`), and exits via `+0x0540 -> +0x0544 -> +0x3558`
when `evalMarkKyberUsed` returns `ok = false`. -/
theorem mdp_kpk_opk_from_02fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqCt dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {chKpkOt chKpkLr chOpk : DirChanges}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)}
    {prev : List (List (BitVec 8))} {sd'' : ProtoSessionData}
    {pt pko20 : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : MdpArgsValid a) (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpko : MdpPkoValid kyberUsedOpt opkUsedOpt pko20)
    (hkpk_dom : ∀ kpkId spkId, kyberUsedOpt = some (kpkId, spkId) →
      chKpkOt.length ≤ 64 ∧ chKpkLr.length ≤ 64 ∧
      DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kpkId.toNat) ∧
      DirValidRead entries lastResortKyberDirBytes chKpkLr
        (decimalBytes kpkId.toNat ++ baseKeysSuffixBytes))
    (hopk_dom : ∀ kpkId spkId opkId,
      kyberUsedOpt = some (kpkId, spkId) → opkUsedOpt = some opkId →
      chOpk.length ≤ 64 ∧
      DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) ∧
      (∃ b rest, dirGetOpt entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) =
        some (b :: rest)))
    (hpa : mallocPhysCost 32 + mallocPhysCost 16 + sops.keyPollPhys + sops.pollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + mallocSlotsCost 16 + sops.keyPollSlots + sops.pollSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hx28 : rb.x28 = a.cxPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (herr : ∀ kpkId spkId chOt' chLr' pa' sa',
      kyberUsedOpt = some (kpkId, spkId) →
      evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey = (false, chOt', chLr') →
      pa - mallocPhysCost 32 - sops.keyPollPhys ≤ pa' →
      sa - mallocSlotsCost 32 - sops.keyPollSlots ≤ sa' →
      (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
        ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
        ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa') ∗ Frame ⊢ Out)
    (hok : ∀ chOt' chLr' chOpk' pa' sa' (rOut : MachineRegs),
      (match kyberUsedOpt with
       | none => chOt' = chKpkOt ∧ chLr' = chKpkLr ∧ chOpk' = chOpk
       | some (kpkId, spkId) =>
         evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey = (true, chOt', chLr') ∧
         chOpk' = match opkUsedOpt with
           | none => chOpk
           | some opkId => dirUpsert chOpk (decimalBytes opkId.toNat) []) →
      pa - mallocPhysCost 32 - mallocPhysCost 16 - sops.keyPollPhys - sops.pollPhys ≤ pa' →
      sa - mallocSlotsCost 32 - mallocSlotsCost 16 - sops.keyPollSlots - sops.pollSlots ≤ sa' →
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 →
      rOut.x28 = a.cxPtr → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x03c0#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
          ptsToUninit (a.futPtr + 0x298#64) 0x28 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0xc80 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          DirOwn m.Block a.kyberPreKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
          DirOwn m.Block a.preKeyStorePtr
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk' ∗
          openatCap ∗ fsEntries dqFs entries ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa' sa' ∗ Frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out)) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x02fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
        ptsTo (a.futPtr + 0x298#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xc80 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        DirOwn m.Block a.kyberPreKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        DirOwn m.Block a.preKeyStorePtr
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
        openatCap ∗ fsEntries dqFs entries ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜AtomSep.CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsret48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                           x26 := spF + 0x380#64, x27 := spF + 0x220#64, x28 := a.cxPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx26, hx27, hx28]
  cases kyberUsedOpt with
  | none =>
    rcases hpko with ⟨hpko_len, hw0_eq2⟩
    sep_rw [split_ptsTo_word32 (a.futPtr + 0x298#64) (n := 16) hpko_len]
    rw [hw0_eq2, show (a.futPtr + 0x298#64) + 4#64 = a.futPtr + 0x29c#64 by bv_omega]
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0xa0 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub
    rw [hr]; dsimp only [spF]; sym_steps 3; sym_bind_regs r03c0
    refine reaches_exit_sub pl ctx 0x03c0#64 ?_
    refine reaches_forget_at (a.futPtr + 0x298#64) 4 ?_
    sep_rw [forget_ptsTo_len (a.futPtr + 0x29c#64) (pko20.drop 4) 16 (by simp [hpko_len]),
      uninit_merge_off a.futPtr 0x298 4 16 0x29c 20,
      uninit_merge_off a.futPtr 0x298 20 20 0x2ac 0x28]
    exact Reaches.mono_pre (by sep_perm)
      (hok chKpkOt chKpkLr chOpk pa sa r03c0 ⟨rfl, rfl, rfl⟩ (by omega) (by omega)
        rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  | some p =>
    rcases p with ⟨kpkId, spkId⟩
    rcases hpko with ⟨hpko_len, hopk_pko, hw8_eq1, hw12_kpk, hw16_spk⟩
    have ⟨hch_ot_cap, hch_lr_cap, hv_ot, hv_lr⟩ := hkpk_dom kpkId spkId rfl
    have hw0_ne2 : word32OfBytesLE pko20 0 ≠ 2#32 := by
      cases opkUsedOpt with
      | none => rw [hopk_pko]; decide
      | some _ => rw [hopk_pko.1]; decide
    refine reaches_pers_extract (vt_slot_mark_kpk hctx) ?_
    sep_rw [split_ptsTo_word32 (a.futPtr + 0x298#64) (n := 16) hpko_len,
      ← uninit_merge_off a.futPtr 0x2ac 16 4 0x2bc 20,
      ← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
      ← uninit_merge_off a.futPtr 0x2c8 8 0x508 0x2d0 0x510,
      ← uninit_merge_off a.futPtr 0x2d0 8 0x500 0x2d8 0x508]
    dsimp only [MdpArgsBlock]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0xa0 hpl hctx mdpWin025cAtom_ok rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub
    rw [hr]; dsimp only [spF]; sym_steps 2; sym_branch hbeq2
    · simp only [beq_iff_eq] at hbeq2; exact False.elim (hw0_ne2 (by bv_omega))
    · sym_steps 2
      have hpko_q_u32 : (ptsToU32 (a.futPtr + 0x298#64) .full (word32OfBytesLE pko20 0) ∗
          ptsTo (a.futPtr + 0x29c#64) .full (pko20.drop 4)) =
          (ptsToU128 (a.futPtr + 0x298#64) .full (word128OfBytesLE pko20 0) ∗
            ptsToU32 (a.futPtr + 0x2a8#64) .full spkId) := by
        have hre := (split_ptsTo_word32 (a.futPtr + 0x298#64) (n := 16) hpko_len).symm
        rw [show (a.futPtr + 0x298#64) + 4#64 = a.futPtr + 0x29c#64 by bv_omega] at hre
        rw [hre, split_ptsTo_word128 (a.futPtr + 0x298#64) (n := 4) hpko_len,
            split_ptsTo_word32 ((a.futPtr + 0x298#64) + 16#64) (n := 0) (by simp [hpko_len])]
        have hnil : List.drop 4 (List.drop 16 pko20) = [] := by simp [hpko_len]
        rw [hnil, AtomSep.ptsTo_nil, sepConj_emp, hw16_spk]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [hpko_q_u32]
      sym_steps 3
      have h2ac_split := u128_pko_eq_4_u32 (a.futPtr + 0x2ac#64) hpko_len
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2ac_split
      rw [hw8_eq1, hw12_kpk] at h2ac_split
      sep_rw [h2ac_split]
      sym_steps 9; sym_step; sym_bind_regs rCallK
      have hsimdCK : SimdV10To15Eq rb0 rCallK := simdV10To15Eq_upd (simdV10To15Eq_upd (simdV10To15Eq_upd hsimd))
      refine reaches_blr_call (rb := rCallK) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0xe8#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (hs.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64) kpkId spkId pa sa))
        hspF_al rfl (by dsimp [markKyberPreKeyUsedSpec]; omega)
        (by dsimp only [markKyberPreKeyUsedSpec]
            rw [pure_eq_emp ⟨rfl, by dsimp only [rCallK]; simp, by dsimp only [rCallK]; simp, rfl, by omega, by omega⟩, emp_sepConj]
            sep_frame; exact Entails.rfl) fun rK1 hcsK1 => ?_
      dsimp only [markKyberPreKeyUsedSpec]; sym_open_inv as ⟨hvt_k1⟩
      have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdCK hcsK1
      rw [regs_eq_of_fields rK1
        { rK1 with sp := rb0.sp - 0xcf0#64,
                   x1 := pl.atomAddr markKyberPreKeyUsedFutVtAtom.id,
                   x19 := a.futPtr, x20 := a.pollSretPtr, x26 := (rb0.sp - 0xcf0#64) + 0x380#64,
                   x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
        (hsp := hcsK1.sp_eq) (h1 := hvt_k1) (h19 := hcsK1.x19_eq) (h20 := hcsK1.x20_eq)
        (h26 := hcsK1.x26_eq) (h27 := hcsK1.x27_eq) (h28 := hcsK1.x28_eq)]
      sym_steps 3; sym_bind_regs r0160
      refine reaches_exit_sub pl ctx 0x0160#64 ?_ (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega)
      refine reaches_with_fut_vt hs.vt_mark_kpk ?_
      dsimp only [PreKeySignalMessageOwn]
      sym_open_inv as ⟨pad7Pm, hct248, hpad7Pm⟩
      sep_rw [← uninit_merge (rb0.sp - 0xcf0#64) 0x2f0 0x990 0xc80,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x2f0 32 0x970 0x310 0x990,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x310 4 0x96c 0x314 0x970,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x314 0xdc 0x890 0x3f0 0x96c,
        ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 48 0x860 0x420 0x890]
      refine reaches_with_mdpSub mdpWin0060Atom 0x0060 0x100 hpl hctx mdpWin0060Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun hsub2 _ => ?_
      have _ := hsub2
      sym_steps 3; sym_step; sym_bind_regs rPollK
      have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK1)
      refine reaches_blr_call (rb := rPollK) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0060Atom.id 0x0060).atomAddr mdpWin0060Atom.id + 0x110#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (hs.poll_mark_kpk_ok ((rb0.sp - 0xcf0#64) + 0x3f0#64) rK1.x0 a.kyberPreKeyStorePtr
            (a.ctPtr + 0xa8#64) kpkId spkId dqCt dqFs entries chKpkOt chKpkLr pm.baseKey
            (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
        hspF_al rfl (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
        (by dsimp only [markKyberPreKeyUsedPollSpec]
            rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hkpk_80, hch_ot_cap, hch_lr_cap, hv_ot, hv_lr, by omega, by omega⟩, emp_sepConj]
            sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
      dsimp only [markKyberPreKeyUsedPollSpec]
      rcases hmk_eq : evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey with ⟨okK, chOt', chLr'⟩
      dsimp only
      sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
      have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
      have hpm_repack : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
          ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
          ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
          LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
          ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
          ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
          ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
        dsimp only [PreKeySignalMessageOwn]
        refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
        exact pure_sepConj_intro_left ⟨hct248, hpad7Pm⟩ Entails.rfl
      refine reaches_apply_sub hpm_repack (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_sub
        (boxedFut32MarkKyber_to_raw m.Block rK1.x0 a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64) kpkId spkId 1#8)
        (by sep_frame; exact Entails.rfl) ?_
      cases okK with
      | false =>
        simp only [PollReadyUnitResultOwn, Bool.false_eq_true, ↓reduceIte]
        sep_rw [relocHead_speAny m.Block ((rb0.sp - 0xcf0#64) + 0x3f0#64) a.pollSretPtr hsret48]
        sym_open_inv as ⟨w0, tail40, hw0_pair, ht40⟩
        rcases hw0_pair with ⟨hw0_ne2_ok, hw0_ne3⟩
        rw [regs_eq_of_fields rK2
          { rK2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                     x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
          (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq)
          (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq) (h28 := hcsK2.x28_eq)]
        sym_steps 2; sym_branch hbne3; swap
        · exact False.elim (neg3_add3_ne_zero hw0_ne3 (by simpa using hbne3))
        · sym_bind_regs r0350; refine reaches_exit_sub pl ctx 0x0350#64 ?_
          refine Reaches.mono_pre
            (by dsimp only [MdpFutDropSite.dstOff, MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, ptsToU64]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                sep_frame; exact Entails.rfl)
            (mdp_fut_drop_025c .markKpk m a hs (rb0 := rb0) (rb := r0350) (rem := rem) (pa := pa2) (sa := sa2)
              (futPtr := rK1.x0) (w23 := w0) (tail40 := tail40)
              hpl hctx hm ha hsp0 hf_le (by omega) ht40 rfl rfl rfl rfl rfl rfl rfl
              (simdV10To15Eq_upd hsimdK2) fun r0394 f_sp f_19 f_20 f_w22 f_23 f_26 f_27 f_28 f_simd => ?_)
          dsimp only [MdpFutDropSite.exitOff, MdpFutDropSite.dstOff]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x138 hpl hctx mdpWin025cAtom_ok rfl
            (by sep_frame; exact Entails.rfl) fun hsub3 _ => ?_
          have _ := hsub3
          rw [regs_eq_of_fields r0394
            { r0394 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                         x23 := w0, x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
            (hsp := f_sp) (h19 := f_19) (h20 := f_20) (h23 := f_23) (h26 := f_26) (h27 := f_27) (h28 := f_28)]
          sym_steps 1; sym_branch hbne2; swap
          · exact False.elim (neg2_add2_ne_zero hw0_ne2_ok (by simpa using hbne2))
          · sym_bind_regs r0540; refine reaches_exit_sub pl ctx 0x0540#64 ?_
            refine reaches_with_mdpSub mdpWin0538Atom 0x0538 0x08 hpl hctx mdpWin0538Atom_ok rfl
              (by sep_frame; exact Entails.rfl) fun hsub4 _ => ?_
            have _ := hsub4
            sym_steps 1; sym_bind_regs r0544; refine reaches_exit_sub pl ctx 0x0544#64 ?_
            refine reaches_forget_at (a.futPtr + 0x298#64) 16 ?_
            refine reaches_forget_at (a.futPtr + 0x2a8#64) 4 ?_
            refine reaches_forget_at (a.futPtr + 0x2ac#64) 4 ?_
            refine reaches_forget_at (a.futPtr + 0x2b0#64) 4 ?_
            refine reaches_forget_at (a.futPtr + 0x2b4#64) 4 ?_
            refine reaches_forget_at (a.futPtr + 0x2b8#64) 4 ?_
            refine reaches_forget_at (a.futPtr + 0x2bc#64) 4 ?_
            sep_rw [uninit_merge_off a.futPtr 0x298 16 4 0x2a8 20,
              uninit_merge_off a.futPtr 0x298 20 4 0x2ac 24,
              uninit_merge_off a.futPtr 0x298 24 4 0x2b0 28,
              uninit_merge_off a.futPtr 0x298 28 4 0x2b4 32,
              uninit_merge_off a.futPtr 0x298 32 4 0x2b8 36,
              uninit_merge_off a.futPtr 0x298 36 4 0x2bc 0x28,
              uninit_merge_off a.futPtr 0x2c1 7 16 0x2c8 23,
              uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
              uninit_merge_off (rb0.sp - 0xcf0#64) 0x314 0xdc 48 0x3f0 0x10c,
              uninit_merge_off (rb0.sp - 0xcf0#64) 0x314 0x10c 0x860 0x420 0x96c,
              ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x314 0x6c 0x900 0x380 0x96c,
              ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x380 32 0x8e0 0x3a0 0x900,
              ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3a0 4 0x8dc 0x3a4 0x8e0]
            have hstack_err : (ptsToUninit ((rb0.sp - 0xcf0#64) + 0x2f0#64) 36 ∗
                (ptsToUninit (rb0.sp - 0xcf0#64) 0x2f0 ∗
                  ptsToUninit ((rb0.sp - 0xcf0#64) + 0x314#64) 0x6c ∗
                  ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x8dc)) ⊢
                (ptsToUninit (rb0.sp - 0xcf0#64) 0x380 ∗
                  ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x8dc) := by
              have hm1 := uninit_merge (rb0.sp - 0xcf0#64) 0x2f0 36 0x314 (by decide) (by omega)
              have hm2 := uninit_merge (rb0.sp - 0xcf0#64) 0x314 0x6c 0x380 (by decide) (by omega)
              refine Entails.of_eq ?_
              rw [← hm2, ← hm1]; sep_perm
            have hw22_0544 : r0544.x22.truncate 32 = word32OfBytesLE tail40 0 := f_w22
            exact Reaches.mono_pre
              (by dsimp only [MdpArgsBlock, PollReadyVecResultOwn, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
              (mdp_store_err_free_pt_0544 m a hs (rb0 := rb0) (rb := r0544) (rem := rem) (pa := pa2) (sa := sa2)
                (errScratchPtr := (rb0.sp - 0xcf0#64) + 0x2f0#64) (w0 := w0) (pt := pt) (tail40 := tail40)
                (prev := prev) (curr := some sd'')
                (StackRest := ptsToUninit (rb0.sp - 0xcf0#64) 0x2f0 ∗
                  ptsToUninit ((rb0.sp - 0xcf0#64) + 0x314#64) 0x6c ∗
                  ptsToUninit ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x8dc)
                (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
                  DirOwn m.Block a.kyberPreKeyStorePtr
                    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
                  DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
                    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
                  DirOwn m.Block a.preKeyStorePtr
                    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
                  openatCap ∗ fsEntries dqFs entries ∗ Frame)
                hpl hctx hm ha hsp0 hf_le (by omega) ht40 (by bv_omega) hstack_err
                rfl rfl rfl rfl hw22_0544 rfl rfl rfl
                (simdV10To15Eq_upd (simdV10To15Eq_upd f_simd))
                (Entails.trans (by sep_perm) (herr kpkId spkId chOt' chLr' pa2 sa2 rfl hmk_eq (by omega) (by omega))))
      | true =>
        simp only [PollReadyUnitResultOwn, ↓reduceIte, resultOkNeg2Word]
        sym_open_inv as ⟨tail40, _, ht40⟩
        rw [show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega]
        rw [regs_eq_of_fields rK2
          { rK2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                     x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
          (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h20 := hcsK2.x20_eq)
          (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq) (h28 := hcsK2.x28_eq)]
        sym_steps 3; sym_bind_regs r0350; refine reaches_exit_sub pl ctx 0x0350#64 ?_
        refine Reaches.mono_pre
          (by dsimp only [MdpFutDropSite.dstOff, MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, ptsToU64]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              sep_frame; exact Entails.rfl)
          (mdp_fut_drop_025c .markKpk m a hs (rb0 := rb0) (rb := r0350) (rem := rem) (pa := pa2) (sa := sa2)
            (futPtr := rK1.x0) (w23 := -2#64) (tail40 := tail40)
            hpl hctx hm ha hsp0 hf_le (by omega) ht40 rfl rfl rfl rfl rfl rfl rfl
            (simdV10To15Eq_upd hsimdK2) fun r0394 f_sp f_19 f_20 _ f_23 f_26 f_27 f_28 f_simd => ?_)
        dsimp only [MdpFutDropSite.exitOff, MdpFutDropSite.dstOff]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x2f0#64)
          (bs := leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40.drop 20) 0))
          32 rfl (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x310#64) 4 ?_
        sep_rw [uninit_merge (rb0.sp - 0xcf0#64) 0x2f0 32 0x310,
          uninit_merge (rb0.sp - 0xcf0#64) 0x310 4 0x314,
          uninit_merge (rb0.sp - 0xcf0#64) 0x314 0xdc 0x3f0,
          uninit_merge (rb0.sp - 0xcf0#64) 0x3f0 48 0x420,
          uninit_merge (rb0.sp - 0xcf0#64) 0x420 0x860 0xc80]
        cases opkUsedOpt with
        | none =>
          rw [hopk_pko]
          refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x138 hpl hctx mdpWin025cAtom_ok rfl
            (by sep_frame; exact Entails.rfl) fun hsub3 _ => ?_
          have _ := hsub3
          rw [regs_eq_of_fields r0394
            { r0394 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                         x23 := -2#64, x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
            (hsp := f_sp) (h19 := f_19) (h20 := f_20) (h23 := f_23) (h26 := f_26) (h27 := f_27) (h28 := f_28)]
          sym_steps 4; sym_bind_regs r03c0; refine reaches_exit_sub pl ctx 0x03c0#64 ?_
          refine reaches_forget_at (a.futPtr + 0x298#64) 16 ?_
          refine reaches_forget_at (a.futPtr + 0x2a8#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2ac#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2b0#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2b4#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2b8#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2bc#64) 4 ?_
          sep_rw [uninit_merge_off a.futPtr 0x298 16 4 0x2a8 20,
            uninit_merge_off a.futPtr 0x298 20 4 0x2ac 24,
            uninit_merge_off a.futPtr 0x298 24 4 0x2b0 28,
            uninit_merge_off a.futPtr 0x298 28 4 0x2b4 32,
            uninit_merge_off a.futPtr 0x298 32 4 0x2b8 36,
            uninit_merge_off a.futPtr 0x298 36 4 0x2bc 0x28,
            uninit_merge_off a.futPtr 0x2c1 7 16 0x2c8 23,
            uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517]
          exact Reaches.mono_pre
            (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
            (hok chOt' chLr' chOpk pa2 sa2 r03c0 ⟨hmk_eq, rfl⟩ (by omega) (by omega)
              rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd f_simd))
        | some opkId =>
          rcases hopk_pko with ⟨hw0_eq1, hw4_opk⟩
          rcases hopk_dom kpkId spkId opkId rfl rfl with ⟨hch_opk_cap, hv_opk, bOpk, restOpk, hopk_get⟩
          rw [hw0_eq1, hw4_opk]
          sep_rw [← uninit_merge_off a.futPtr 0x2c8 8 8 0x2d0 16]
          refine reaches_pers_extract_any (vt_slot_remove_opk hctx) ?_
          refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x138 hpl hctx mdpWin025cAtom_ok rfl
            (by sep_frame; exact Entails.rfl) fun hsub3 _ => ?_
          have _ := hsub3
          rw [regs_eq_of_fields r0394
            { r0394 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                         x23 := -2#64, x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
            (hsp := f_sp) (h19 := f_19) (h20 := f_20) (h23 := f_23) (h26 := f_26) (h27 := f_27) (h28 := f_28)]
          sym_steps 7; sym_step; sym_bind_regs rCallO
          have hsimdCO : SimdV10To15Eq rb0 rCallO := simdV10To15Eq_upd f_simd
          refine reaches_blr_call (rb := rCallO) (cap := rem)
            (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin025cAtom.id 0x25c).atomAddr mdpWin025cAtom.id + 0x158#64)
            (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
              (hs.remove_opk_ok a.preKeyStorePtr opkId pa2 sa2))
            hspF_al rfl (by dsimp [removePreKeySpec, boxed16IdTraitSpec]; omega)
            (by dsimp only [removePreKeySpec, boxed16IdTraitSpec]
                rw [pure_eq_emp ⟨rfl, by dsimp only [rCallO]; simp, by omega, by omega⟩, emp_sepConj]
                sep_frame; exact Entails.rfl) fun rO1 hcsO1 => ?_
          dsimp only [removePreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_o1⟩
          have hsimdO1 : SimdV10To15Eq rb0 rO1 := simdV10To15Eq_step hsimdCO hcsO1
          rw [regs_eq_of_fields rO1
            { rO1 with sp := rb0.sp - 0xcf0#64,
                       x1 := pl.atomAddr removePreKeyFutVtAtom.id,
                       x19 := a.futPtr, x20 := a.pollSretPtr, x26 := (rb0.sp - 0xcf0#64) + 0x380#64,
                       x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
            (hsp := hcsO1.sp_eq) (h1 := hvt_o1) (h19 := hcsO1.x19_eq) (h20 := hcsO1.x20_eq)
            (h26 := hcsO1.x26_eq) (h27 := hcsO1.x27_eq) (h28 := hcsO1.x28_eq)]
          sym_steps 3; sym_bind_regs r00bc
          refine reaches_exit_sub pl ctx 0x00bc#64 ?_ (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega)
          refine reaches_with_fut_vt hs.vt_remove_opk ?_
          dsimp only
          sep_rw [← uninit_merge (rb0.sp - 0xcf0#64) 0x320 0x960 0xc80,
            ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x320 32 0x940 0x340 0x960,
            ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x340 4 0x93c 0x344 0x940,
            ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x344 0xac 0x890 0x3f0 0x93c,
            ← uninit_merge_off (rb0.sp - 0xcf0#64) 0x3f0 48 0x860 0x420 0x890]
          refine reaches_with_mdpSub mdpWin0060Atom 0x0060 0x5c hpl hctx mdpWin0060Atom_ok rfl
            (by sep_frame; exact Entails.rfl) fun hsub4 _ => ?_
          have _ := hsub4
          sym_steps 3; sym_step; sym_bind_regs rPollO
          have hsimdPO : SimdV10To15Eq rb0 rPollO := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdO1)
          refine reaches_blr_call (rb := rPollO) (cap := rem)
            (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0060Atom.id 0x0060).atomAddr mdpWin0060Atom.id + 0x6c#64)
            (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
              (hs.poll_remove_opk_ok ((rb0.sp - 0xcf0#64) + 0x3f0#64) rO1.x0 a.preKeyStorePtr
                opkId dqFs entries chOpk (pa2 - mallocPhysCost 16) (sa2 - mallocSlotsCost 16)))
            hspF_al rfl (by dsimp [removePreKeyPollSpec]; omega)
            (by dsimp only [removePreKeyPollSpec]
                rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hch_opk_cap, hv_opk, by omega, by omega⟩, emp_sepConj]
                sep_frame; exact Entails.rfl) fun rO2 hcsO2 => ?_
          dsimp only [removePreKeyPollSpec]
          sym_open_inv as ⟨pa3, sa3, hpa3, hsa3⟩
          rw [hopk_get]
          simp only [PollReadyUnitResultOwn, ↓reduceIte, resultOkNeg2Word]
          sym_open_inv as ⟨tail40O, _, ht40O⟩
          rw [show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega]
          refine reaches_bupd_sub
            (boxedFut16Id_to_raw m.Block rO1.x0 a.preKeyStorePtr opkId 1#8)
            (by sep_frame; exact Entails.rfl) ?_
          have hsimdO2 : SimdV10To15Eq rb0 rO2 := simdV10To15Eq_step hsimdPO hcsO2
          rw [regs_eq_of_fields rO2
            { rO2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                       x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
            (hsp := hcsO2.sp_eq) (h19 := hcsO2.x19_eq) (h20 := hcsO2.x20_eq)
            (h26 := hcsO2.x26_eq) (h27 := hcsO2.x27_eq) (h28 := hcsO2.x28_eq)]
          sym_steps 3; sym_bind_regs r025c; refine reaches_exit_sub pl ctx 0x025c#64 ?_
          refine Reaches.mono_pre
            (by dsimp only [MdpFutDropSite.dstOff, MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, ptsToU64]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                sep_frame; exact Entails.rfl)
            (mdp_fut_drop_025c .removeOpk m a hs (rb0 := rb0) (rb := r025c) (rem := rem) (pa := pa3) (sa := sa3)
              (futPtr := rO1.x0) (w23 := -2#64) (tail40 := tail40O)
              hpl hctx hm ha hsp0 hf_le (by omega) ht40O rfl rfl rfl rfl rfl rfl rfl
              (simdV10To15Eq_upd hsimdO2) fun r02a0 g_sp g_19 g_20 _ g_23 g_26 g_27 g_28 g_simd => ?_)
          dsimp only [MdpFutDropSite.exitOff, MdpFutDropSite.dstOff]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x44 hpl hctx mdpWin025cAtom_ok rfl
            (by sep_frame; exact Entails.rfl) fun hsub5 _ => ?_
          have _ := hsub5
          rw [regs_eq_of_fields r02a0
            { r02a0 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                         x23 := -2#64, x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
            (hsp := g_sp) (h19 := g_19) (h20 := g_20) (h23 := g_23) (h26 := g_26) (h27 := g_27) (h28 := g_28)]
          sym_steps 2; sym_bind_regs r03c0; refine reaches_exit_sub pl ctx 0x03c0#64 ?_
          refine reaches_forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x320#64)
            (bs := leBytes128 (word128OfBytesLE (tail40O.drop 4) 0) ++ leBytes128 (word128OfBytesLE (tail40O.drop 20) 0))
            32 rfl (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x340#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x298#64) 16 ?_
          refine reaches_forget_at (a.futPtr + 0x2a8#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2ac#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2b0#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2b4#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2b8#64) 4 ?_
          refine reaches_forget_at (a.futPtr + 0x2bc#64) 4 ?_
          sep_rw [uninit_merge_off a.futPtr 0x298 16 4 0x2a8 20,
            uninit_merge_off a.futPtr 0x298 20 4 0x2ac 24,
            uninit_merge_off a.futPtr 0x298 24 4 0x2b0 28,
            uninit_merge_off a.futPtr 0x298 28 4 0x2b4 32,
            uninit_merge_off a.futPtr 0x298 32 4 0x2b8 36,
            uninit_merge_off a.futPtr 0x298 36 4 0x2bc 0x28,
            uninit_merge_off a.futPtr 0x2c1 7 16 0x2c8 23,
            uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
            uninit_merge (rb0.sp - 0xcf0#64) 0x320 32 0x340,
            uninit_merge (rb0.sp - 0xcf0#64) 0x340 4 0x344,
            uninit_merge (rb0.sp - 0xcf0#64) 0x344 0xac 0x3f0,
            uninit_merge (rb0.sp - 0xcf0#64) 0x3f0 48 0x420,
            uninit_merge (rb0.sp - 0xcf0#64) 0x420 0x860 0xc80]
          exact Reaches.mono_pre
            (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
            (hok chOt' chLr' (dirUpsert chOpk (decimalBytes opkId.toNat) []) pa3 sa3 r03c0
              ⟨hmk_eq, rfl⟩ (by omega) (by omega)
              rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd g_simd))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2
