/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
/-!
# `message_decrypt_prekey` Stage A Part 2d (`Cli.HandshakeDecryptPrekeyFront2d`)
Proves `get_pre_key` polling, `PreKeyRecord::key_pair` fractional borrow + Curve25519 decoding,
and combined `get_kyber_pre_key` + `Option<PreKeyId>` dispatch (`+0x0934 / +0x0968 -> +0x0748`,
plus `.err -> +0x3558`) for `messageDecryptPrekeyClosureAtom` in
[LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d
open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Qp Entails MachineRegs CalleeSavedPreserved AbiCallOk StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsTo_split_own ptsTo_agree extract_pers word64OfBytesLE_leBytes64)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress KeyPair SignalProtocolError)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word RustVecU8Own KeyPairAt KemKeyPairOwn PreKeyRecordOwn ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes OptKeyPairAt PreKeySignalMessageOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (getIdentityKeyPairFutVtAtom getPreKeyFutVtAtom getKyberPreKeyFutVtAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead SpkFileBounded oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes evalGetPreKey evalGetKyberPreKey PollReadyPreKeyResultOwn BoxedFuture16SelfOwn BoxedFuture16IdOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (getPreKeyPollSpec getPreKeyPollSpec_frameX16 getPreKeyPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (preKeyRecordKeyPairSym curveKeyPairDecode CurveKeyPairSerdeResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt preKeyRecordKeyPairSpec preKeyRecordKeyPairSpec_frameX16 preKeyRecordKeyPairSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (relocHead_speAny reaches_materialize_uninit reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Id_to_raw)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv MdpErr3558Pre MdpPpiStackErrOwn regs_eq_of_fields simdV10To15Eq_upd reaches_bupd_sub reaches_with_fut_vt liftMdpSymOk reaches_with_mdpSub neg1_add1_ne_zero neg2_add2_ne_zero split_tail40_words5 split_uninit mdp_ppi_err_drop_kem_15b0)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4 writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32 obtain_bytes7 spe_err_to_any cap64_not_niche cap64_zero_iff VecTailOwn OptBlockOwn unpack_vecU8_full reaches_forget_vec_to_opt split_kp_sret_1 reaches_step_sub reaches_cond_dealloc_sub reaches_cond_dealloc_slot)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2c (mdp_ppi_dispatch_id_kp_3668 mdp_ppi_get_kpk_0934)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  getPreKeyPollSpec_frameX16 getPreKeyPollSpec_frameX30
  preKeyRecordKeyPairSpec_frameX16 preKeyRecordKeyPairSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32

/-! ## 1. Sub-Atom Windows (`0x0968`, `0x0db8`, `0x1428`, `0x14b8`) -/
@[expose] def mdpWin0968Atom : CodeAtom :=
  { id := { unit := "__mdp_front2d", idx := 0x0968 }, align := 4, bytes := [ 0xf9400c29#32, 0x912a83e8#32, 0xaa1c03e1#32, 0xd63f0120#32, 0xf94553f6#32, 0xb1000adf#32, 0x540021c1#32, 0x528000a8#32, 0x14000160#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin0968Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0968Atom 0x968 = true := by decide
@[expose] def mdpWin0db8Atom : CodeAtom :=
  { id := { unit := "__mdp_front2d", idx := 0x0db8 }, align := 4, bytes := [ 0xf94557e8#32, 0xf9428278#32, 0xf9456be9#32, 0xf9455bf7#32, 0xf9003be8#32, 0xf9455fe8#32, 0xa90b57e9#32, 0xf9427e75#32, 0xa908efe8#32, 0xf94563e8#32, 0xf94567fb#32, 0xf9006be8#32, 0xf9400308#32, 0xb4000068#32, 0xaa1503e0#32, 0xd63f0100#32, 0xf9400701#32, 0xb4000081#32, 0xf9400b02#32, 0xaa1503e0#32, 0x94000000#32, 0xb10006df#32, 0x540030c0#32, 0xf9403be8#32, 0x912503e0#32, 0xf904a3f6#32, 0xf904abf7#32, 0xf904a7e8#32, 0xf94047e8#32, 0xf904b7fb#32, 0xf904afe8#32, 0xf9406be8#32, 0xf904b3e8#32, 0xf9405be8#32, 0xf904bbe8#32, 0x910fc3e8#32, 0x94000000#32, 0x394fc3e8#32, 0x7100051f#32, 0x54003321#32, 0xf941fffa#32, 0xf94203f7#32, 0xf94207f5#32, 0xf9420bf8#32, 0xf9420ffb#32, 0xf94213e8#32, 0xf9005be8#32, 0xb40000b6#32, 0xf9403be0#32, 0xaa1603e1#32, 0x52800022#32, 0x94000000#32, 0xf94047e1#32, 0xb4000081#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32, 0xd360fef6#32, 0xaa1a03eb#32, 0xf9006bf8#32, 0xaa1503ea#32, 0x910e03fa#32, 0x3953c668#32, 0xd348ff75#32, 0x370037c8#32, 0x140001cf#32 ].flatMap leBytes32, relocs := [ { offset := 0x50, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x90, kind := .call26, target := .sym preKeyRecordKeyPairSym false, addend := 0 }, { offset := 0xcc, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0xe0, kind := .call26, target := .sym rustDeallocSym false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin0db8Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin0db8Atom 0xdb8 = true := by decide
@[expose] def mdpWin1428Atom : CodeAtom :=
  { id := { unit := "__mdp_front2d", idx := 0x1428 }, align := 4, bytes := [ 0xf94047ea#32, 0xf9403beb#32, 0xd360fef6#32, 0x3953c668#32, 0xd348ff75#32, 0x37000ba8#32, 0x1400006e#32 ].flatMap leBytes32, relocs := [  ] }
set_option maxRecDepth 200000 in theorem mdpWin1428Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1428Atom 0x1428 = true := by decide
@[expose] def mdpWin14b8Atom : CodeAtom :=
  { id := { unit := "__mdp_front2d", idx := 0x14b8 }, align := 4, bytes := [ 0xb943f7e8#32, 0xb8471349#32, 0x910b2278#32, 0xf94217ea#32, 0x3cc78340#32, 0xf9405ff5#32, 0xb8043348#32, 0x3950c3e8#32, 0xb903c3e9#32, 0x2a0903e9#32, 0x390a23e8#32, 0xb8443348#32, 0xf90143ea#32, 0x9112c66a#32, 0xb9000149#32, 0xf9420be9#32, 0xb904b668#32, 0xf94207e8#32, 0x3d807f00#32, 0x3cc98340#32, 0xf9026668#32, 0xf94143e8#32, 0xf9026a69#32, 0x394a23e9#32, 0xf9027668#32, 0x52800028#32, 0x3d808700#32, 0x3913c269#32, 0x3912c268#32, 0xb40000b6#32, 0xf9403be0#32, 0xaa1603e1#32, 0x52800022#32, 0x94000000#32, 0xa948efe1#32, 0xb4010921#32, 0xf9406be0#32, 0x52800022#32, 0x94000000#32, 0x14000845#32 ].flatMap leBytes32, relocs := [ { offset := 0x84, kind := .call26, target := .sym rustDeallocSym false, addend := 0 }, { offset := 0x98, kind := .call26, target := .sym rustDeallocSym false, addend := 0 } ] }
set_option maxRecDepth 200000 in theorem mdpWin14b8Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin14b8Atom 0x14b8 = true := by decide

/-! ## 2. Fractional `Qp.half` Borrow & Unborrow for `&PreKeyRecord` (`56` B) -/
private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := fun h => by
  have hq : Qp.half.val = Qp.full.val := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _; rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem ptsTo_half_merge_agree {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)} (hlen : bs1.length = bs2.length) :
    (ptsTo addr (.own Qp.half) bs1 ∗ ptsTo addr (.own Qp.half) bs2) ⊢ ⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2 := by
  refine Entails.trans (extract_pers (ptsTo_agree hlen)) (pure_sepConj_elim_left fun heq => ?_)
  subst heq; refine pure_sepConj_intro_left rfl ?_; rw [ptsTo_half_split]; exact Entails.rfl

private theorem ptsToU64_half_merge_agree {addr w1 w2 : BitVec 64} :
    (ptsToU64 addr (.own Qp.half) w1 ∗ ptsToU64 addr (.own Qp.half) w2) ⊢ ⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2 := by
  unfold ptsToU64; refine Entails.trans (ptsTo_half_merge_agree (by simp)) (pure_sepConj_elim_left fun heq => ?_)
  exact pure_sepConj_intro_left (by simpa only [word64OfBytesLE_leBytes64] using congrArg (fun bs => word64OfBytesLE bs 0) heq) Entails.rfl

/-- Caller's retained `Qp.half` witness for a stack-copied `PreKeyRecord` (`56` B at `recPtr`). -/
private def PreKeyRecHalfWitness (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    (capPub : Nat) (pubPtr : BitVec 64) (pubBs : List (BitVec 8))
    (capPriv : Nat) (privPtr : BitVec 64) (privBs : List (BitVec 8))
    (opkId : BitVec 32) (pad4 : List (BitVec 8)) : SepProp :=
  ptsToU64 recPtr (.own Qp.half) (BitVec.ofNat 64 capPub) ∗
  ptsToU64 (recPtr + 8#64) (.own Qp.half) pubPtr ∗
  ptsToU64 (recPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 pubBs.length) ∗
  ptsTo pubPtr (.own Qp.half) pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
  ptsToU64 (recPtr + 24#64) (.own Qp.half) (BitVec.ofNat 64 capPriv) ∗
  ptsToU64 (recPtr + 32#64) (.own Qp.half) privPtr ∗
  ptsToU64 (recPtr + 40#64) (.own Qp.half) (BitVec.ofNat 64 privBs.length) ∗
  ptsTo privPtr (.own Qp.half) privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
  ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)

private theorem vec_borrow_half (block : BitVec 64 → Nat → SepProp) {hdrPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗ ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.half) bs ∗ ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗ ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr (.own Qp.half) bs := by
  dsimp only [ptsToU64]; rw [ptsTo_half_split hdrPtr, ptsTo_half_split (hdrPtr + 8#64), ptsTo_half_split (hdrPtr + 16#64), ptsTo_half_split bufPtr]
  have hbody : ptsTo bufPtr (.own Qp.half) bs = (if cap = 0 then emp else ptsTo bufPtr (.own Qp.half) bs ∗ (if Dfrac.own Qp.half = Dfrac.full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) := by
    cases cap with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  have hpack : (ptsTo hdrPtr (.own Qp.half) (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 bufPtr) ∗ ptsTo (hdrPtr + 16#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo bufPtr (.own Qp.half) bs) ⊢ RustVecU8Own block hdrPtr (.own Qp.half) bs := by
    unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [pure_eq_emp ⟨hhdr, hle, hc63, hne, hbnd⟩, emp_sepConj, ← hbody]; dsimp only [ptsToU64]; sep_perm
  exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ hpack)

private theorem reaches_vec_unborrow_to_opt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp} (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢ (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗ ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗ ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr (.own Qp.half) bs ∗ VecTailOwn block bufPtr bs.length cap) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit hdrPtr 24 ∗ OptBlockOwn block bufPtr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RustVecU8Own]; sym_open_inv as ⟨cap', bufPtr', _, hle', _, _, _⟩
  have hbody : (if cap' = 0 then emp else ptsTo bufPtr' (.own Qp.half) bs ∗ (if Dfrac.own Qp.half = Dfrac.full then ptsToUninit (bufPtr' + BitVec.ofNat 64 bs.length) (cap' - bs.length) ∗ block bufPtr' cap' else emp)) = ptsTo bufPtr' (.own Qp.half) bs := by
    cases cap' with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  rw [hbody]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr) (w1 := BitVec.ofNat 64 cap') (w2 := BitVec.ofNat 64 cap)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 8#64) (w1 := bufPtr') (w2 := bufPtr)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 16#64) (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr => ?_; subst hptr
  sep_rw [ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl]
  refine reaches_forget_u64 hdrPtr _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (hdrPtr + 8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (hdrPtr + 16#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit hdrPtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit hdrPtr 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_forget_vec_to_opt block bufPtr' bs cap hle hbnd (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_cancel) hk)

private theorem preKeyRecord_borrow_half (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64} {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    (hrec : recPtr.toNat + 56 ≤ 2 ^ 64) (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hcapPub63 : capPub < 2 ^ 63) (hpub_ne : pubPtr ≠ 0#64) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hcapPriv63 : capPriv < 2 ^ 63) (hpriv_ne : privPtr ≠ 0#64) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64) :
    (ptsToU64 recPtr .full (BitVec.ofNat 64 capPub) ∗ ptsToU64 (recPtr + 8#64) .full pubPtr ∗ ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 pubBs.length) ∗
      ptsTo pubPtr .full pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
      ptsToU64 (recPtr + 24#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (recPtr + 32#64) .full privPtr ∗ ptsToU64 (recPtr + 40#64) .full (BitVec.ofNat 64 privBs.length) ∗
      ptsTo privPtr .full privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
      ptsTo (recPtr + 48#64) .full (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
      PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4 := by
  have hv1 := vec_borrow_half block (hdrPtr := recPtr) (by omega) hpub_le hcapPub63 hpub_ne hpub_bnd
  have hv2 := vec_borrow_half block (hdrPtr := recPtr + 24#64) (by bv_omega) hpriv_le hcapPriv63 hpriv_ne hpriv_bnd
  rw [ptsTo_half_split (recPtr + 48#64) (leBytes32 opkId ++ pad4)]
  have hid_sp : ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4) = (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗ ptsTo (recPtr + 52#64) (.own Qp.half) pad4) := by
    have hp := ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half) (bs1 := leBytes32 opkId) (bs2 := pad4) (by simp [hl4])
    dsimp only [ptsToU32]; simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  have hpack : (RustVecU8Own block recPtr (.own Qp.half) pubBs ∗ RustVecU8Own block (recPtr + 24#64) (.own Qp.half) privBs ∗ ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)) ⊢ PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId := by
    rw [hid_sp]; unfold PreKeyRecordOwn; refine Entails.trans ?_ (sepExists_intro _ pad4); rw [pure_eq_emp ⟨hrec, hl4⟩, emp_sepConj]; sep_perm
  unfold PreKeyRecHalfWitness; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 ⊢
  sep_rw [hv1]; sep_rw [hv2]; exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ hpack)

private theorem reaches_preKeyRecord_unborrow {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64} {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    {post : BitVec 64 → SepProp} (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64)
    (hperm : P ⊢ (PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
      PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit recPtr 56 ∗ OptBlockOwn block pubPtr capPub ∗ OptBlockOwn block privPtr capPriv ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [PreKeyRecordOwn, PreKeyRecHalfWitness]; sym_open_inv as ⟨pad4', _, hl4'⟩
  have hid_jn : (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗ ptsTo (recPtr + 52#64) (.own Qp.half) pad4') = ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4') := by
    have hp := (ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half) (bs1 := leBytes32 opkId) (bs2 := pad4') (by simp [hl4'])).symm
    dsimp only [ptsToU32]; simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  sep_rw [Entails.of_eq hid_jn]
  sep_rw [ptsTo_half_merge_agree (addr := recPtr + 48#64) (bs1 := leBytes32 opkId ++ pad4') (bs2 := leBytes32 opkId ++ pad4) (by simp [hl4', hl4])]
  refine reaches_forget_ptsTo_len (recPtr + 48#64) (bs := leBytes32 opkId ++ pad4) 8 (by simp [hl4]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_to_opt block recPtr pubPtr capPub pubBs hpub_le hpub_bnd (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_to_opt block (recPtr + 24#64) privPtr capPriv privBs hpriv_le hpriv_bnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit recPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit recPtr 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 3. `PreKeyRecord::key_pair` `Ok` (`+0x14b8 -> +0x0748`) & `Err` (`+0x0e58 -> +0x3558`) -/
set_option maxHeartbeats 400000 in
/-- Copies the unaligned 64-byte `ourOpkKp` from `spF + 1009` to `a.futPtr + 0x4b1` and sets tag `1#8` at `a.futPtr + 0x4b0` (`+0x14b8 -> +0x152c` in `mdpWin14b8Atom`). -/
private theorem mdp_copy_opk_14b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent (CodeAtomLoaded mdpWin14b8Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs) (spF : BitVec 64) (ourOpkKp : KeyPair)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_26 : r.x26 = spF + 0x380#64) (hsimd : SimdV10To15Eq rb0 r) :
    Reaches onExit ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8).atomAddr mdpWin14b8Atom.id + 0#64)
      ((CodeAtomLoaded mdpWin14b8Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8) ∗ ctx) ∗
        regsOwn r ∗ CurveKeyPairSerdeResultOwn m.Block (spF + 1008#64) .full (.ok ourOpkKp) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x280#64) 8 ∗ ptsToUninit (spF + 0x288#64) 1 ∗ ptsToUninit (spF + 0x3c0#64) 7 ∗
        ptsToUninit (a.futPtr + 0x4b0#64) 65)
      (fun pc' => ⌜pc' = (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8).atomAddr mdpWin14b8Atom.id + 0x74#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧ r'.x21 = a.futPtr + 0x390#64 ∧
          r'.x22 = r.x22 ∧ r'.x24 = a.futPtr + 0x2c8#64 ∧ r'.x25 = r.x25 ∧ r'.x26 = spF + 0x380#64 ∧
          r'.x28 = r.x28 ∧ r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp) ∗
        ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToUninit (spF + 0x280#64) 8 ∗ ptsToUninit (spF + 0x288#64) 1 ∗ ptsToUninit (spF + 0x3c0#64) 7 ∗
        ptsToUninit (spF + 1008#64) 72) := by
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hsp_lt; have _ := hspF_al
  have h4b0_sp : ptsToUninit (a.futPtr + 0x4b0#64) 65 = (ptsToUninit (a.futPtr + 0x4b0#64) 1 ∗ ptsToUninit (a.futPtr + 0x4b1#64) 7 ∗ ptsToUninit (a.futPtr + 0x4b8#64) 16 ∗ ptsToUninit (a.futPtr + 0x4c8#64) 8 ∗ ptsToUninit (a.futPtr + 0x4d0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4d8#64) 16 ∗ ptsToUninit (a.futPtr + 0x4e8#64) 8 ∗ ptsToUninit (a.futPtr + 0x4f0#64) 1) := by
    rw [split_uninit (a.futPtr + 0x4b0#64) 1 64 65, show (a.futPtr + 0x4b0#64) + 1#64 = a.futPtr + 0x4b1#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x4b1#64) 7 57 64, show (a.futPtr + 0x4b1#64) + 7#64 = a.futPtr + 0x4b8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x4b8#64) 16 41 57, show (a.futPtr + 0x4b8#64) + 16#64 = a.futPtr + 0x4c8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x4c8#64) 8 33 41, show (a.futPtr + 0x4c8#64) + 8#64 = a.futPtr + 0x4d0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x4d0#64) 8 25 33, show (a.futPtr + 0x4d0#64) + 8#64 = a.futPtr + 0x4d8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x4d8#64) 16 9 25, show (a.futPtr + 0x4d8#64) + 16#64 = a.futPtr + 0x4e8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 0x4e8#64) 8 1 9, show (a.futPtr + 0x4e8#64) + 8#64 = a.futPtr + 0x4f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ := split_kp_sret_1 (spF + 1008#64) (a.futPtr + 0x4b1#64) ourOpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq h4b0_sp]
  refine reaches_materialize_uninit (spF + 0x3c0#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_; obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x4b1#64) 7 (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_; obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x26 := spF + 0x380#64 } (hsp := hr_sp) (h19 := hr_19) (h26 := hr_26)]
  sym_steps to 0x74; simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64, leBytes32_word32_4, List.take, List.drop]
  have hfold_opt : (ptsTo (a.futPtr + 1200#64) .full [BitVec.truncate 8 1#64] ∗ ptsTo (a.futPtr + 1201#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU128 (a.futPtr + 1208#64) .full qMid0 ∗ ptsToU64 (a.futPtr + 1224#64) .full wMid2 ∗ ptsToU64 (a.futPtr + 1232#64) .full wMid3 ∗ ptsToU128 (a.futPtr + 1240#64) .full qMid4 ∗ ptsToU64 (a.futPtr + 1256#64) .full w55 ∗ ptsTo (a.futPtr + 1264#64) .full [a63]) ⊢ OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp) := by
    dsimp only [OptKeyPairAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; dsimp only [ptsToU8, ptsToU64, ptsToU128] at hfold_kp ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_kp ⊢
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ hfold_kp)
  refine reaches_apply_sub hfold_opt (by dsimp only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  refine reaches_forget_ptsTo_len (spF + 640#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 648#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 960#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 1008#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1016#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1032#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1040#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1048#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1064#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1072#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1073#64) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 1008#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 65 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

set_option maxHeartbeats 400000 in
/-- Continuation from `+0x0e58` (`curveKeyPairDecode = .error err`): frees `opkRec` buffers and exits via `mdp_ppi_err_drop_kem_15b0` (`+0x15b0 -> +0x3558`). -/
private theorem mdp_ppi_opk_err_0e58 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {Frame : SepProp}
    {rb0 r : MachineRegs} {rem paO saO capPub capPriv : Nat} {pubPtr privPtr futOpk vtOpk wB0 : BitVec 64}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {curr' : Option ProtoSessionData} {err : SignalProtocolError} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 48 + m.freeStackNeed ≤ rem)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64)
    (hr_sp : r.sp = rb0.sp - 0xcf0#64) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr)
    (hr_22 : r.x22 = BitVec.ofNat 64 capPub) (hr_25 : r.x25 = a.futPtr + 0x4f2#64) (hr_28 : r.x28 = a.cxPtr)
    (hr_29 : r.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 r)
    (hcont_err : ∀ w0 tail40 rErr, tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr →
      rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 →
      rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
        (MdpErr3558Pre m a rb0 rErr rem paO saO w0 tail40 [] curr' ctx Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0e58#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full futOpk ∗
        ptsToU64 (a.futPtr + 0x500#64) .full vtOpk ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        OptBlockOwn m.Block pubPtr capPub ∗ OptBlockOwn m.Block privPtr capPriv ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 1008#64) .full (.error err) ∗
        ptsToUninit spF 0x70 ∗ ptsToU64 (spF + 0x70#64) .full pubPtr ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗
        ptsToU64 (spF + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗
        ptsToUninit (spF + 0x438#64) 0x848 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paO saO ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7E, tail16E, _, hl7E, hl16E⟩
  refine reaches_apply_sub (spe_err_to_any m.Block ((spF + 1008#64) + 8#64) err) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 1008#64) + 8#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
  have h40_sp := split_tail40_words5 (((spF + 1008#64) + 8#64) + 8#64) hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp; sep_rw [Entails.of_eq h40_sp]
  refine reaches_with_mdpSub mdpWin0db8Atom 0x0db8 0xa0 hpl hctx mdpWin0db8Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hvcc := hven mdpWin0db8Atom.id 0xcc; have hve0 := hven mdpWin0db8Atom.id 0xe0; have _ := hvcc; have _ := hve0
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := BitVec.ofNat 64 capPub, x25 := a.futPtr + 0x4f2#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h22 := hr_22) (h25 := hr_25) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0xbc; sym_bind_regs rD1Pre; have hsimdD1P : SimdV10To15Eq rb0 rD1Pre := simdV10To15Eq_upd hsimd
  refine reaches_cond_dealloc_slot ctx mdpWin0db8Atom 0x0db8 m rD1Pre spF (spF + 0x70#64) pubPtr capPub paO saO rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0db8Atom.id 0x0db8).atomAddr mdpWin0db8Atom.id + 0xd0#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
    (fun [_] => by
      dsimp only [OptBlockOwn, ptsToU64]; cases capPub with
      | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
      | succ c =>
        have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 := (cap64_zero_iff hcapPub63).not.mpr (Nat.succ_ne_zero c)
        simp only [Nat.succ_ne_zero, ↓reduceIte]; sym_branch hz
        · exact False.elim (hnz (by simpa using hz))
        · sym_steps; sym_call (liftMdpSymOk mdpWin0db8Atom 0x0db8 (dealloc_no_refund_in_hrm_ctx m pubPtr (c + 1) paO saO hpl hrt_ctx hm)); sym_pack_post)
    fun rD1 hcsD1 => ?_
  have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
  rw [regs_eq_of_fields rD1 { rD1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := word64OfBytesLE (bs40.drop 8) 0, x23 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 16) 0, x25 := a.futPtr + 0x4f2#64, x26 := wSpe, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq) (h21 := hcsD1.x21_eq) (h23 := hcsD1.x23_eq) (h24 := hcsD1.x24_eq) (h25 := hcsD1.x25_eq) (h26 := hcsD1.x26_eq) (h27 := hcsD1.x27_eq) (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq)]
  sym_steps to 0xd4; sym_bind_regs rD2Pre; have hsimdD2P : SimdV10To15Eq rb0 rD2Pre := simdV10To15Eq_upd hsimdD1
  refine reaches_cond_dealloc_slot ctx mdpWin0db8Atom 0x0db8 m rD2Pre spF (spF + 0xd0#64) privPtr capPriv paO saO rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0db8Atom.id 0x0db8).atomAddr mdpWin0db8Atom.id + 0xe4#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
    (fun [_] => by
      dsimp only [OptBlockOwn, ptsToU64]; cases capPriv with
      | zero => simp only [↓reduceIte, emp_sepConj]; sym_step; sym_pack_post
      | succ c =>
        have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 := (cap64_zero_iff hcapPriv63).not.mpr (Nat.succ_ne_zero c)
        simp only [Nat.succ_ne_zero, ↓reduceIte]; sym_branch hz
        · exact False.elim (hnz (by simpa using hz))
        · sym_steps; sym_call (liftMdpSymOk mdpWin0db8Atom 0x0db8 (dealloc_no_refund_in_hrm_ctx m privPtr (c + 1) paO saO hpl hrt_ctx hm)); sym_pack_post)
    fun rD2 hcsD2 => ?_
  have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD2P hcsD2
  rw [regs_eq_of_fields rD2 { rD2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := word64OfBytesLE (bs40.drop 8) 0, x23 := word64OfBytesLE bs40 0, x24 := word64OfBytesLE (bs40.drop 16) 0, x25 := a.futPtr + 0x4f2#64, x26 := wSpe, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h20 := hcsD2.x20_eq) (h21 := hcsD2.x21_eq) (h23 := hcsD2.x23_eq) (h24 := hcsD2.x24_eq) (h25 := hcsD2.x25_eq) (h26 := hcsD2.x26_eq) (h27 := hcsD2.x27_eq) (h28 := hcsD2.x28_eq) (h29 := hcsD2.x29_eq)]
  sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdD2
  exit_mdp2b_to ctx 0x15b0#64
  sep_rw [Entails.of_eq h40_sp.symm]
  refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 8 0x61 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 1008#64) + 1#64) 7 hl7E (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1016#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1024#64) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len ((spF + 1008#64) + 56#64) 16 hl16E (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 0x318 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x319 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x320 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x328 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x350 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x360 0x848 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [MdpPpiStackErrOwn, PollReadyVecResultOwn, ptsToU64, spF]; refine Entails.trans (by sep_frame; try exact Entails.rfl) (sepConj_elim_left _ _))
    (mdp_ppi_err_drop_kem_15b0 (Frame := Frame) (rb := rE) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdE (hcont_err wSpe bs40 · hl40))

set_option maxHeartbeats 400000 in
/-- Continuation from `+0x14b8` (`curveKeyPairDecode = .ok ourOpkKp`): copies `ourOpkKp` into `OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp)`, frees `opkRec` buffers, and dispatches `get_identity_key_pair` (`+0x3668 -> +0x0748`). -/
private theorem mdp_ppi_opk_ok_14b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 r : MachineRegs} {rem paO saO capPub capPriv : Nat} {pubPtr privPtr futOpk vtOpk wB0 : BitVec 64}
    {ourSpkKp ourOpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa16 : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 16 ≤ paO) (hsa16 : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 16 ≤ saO)
    (hcapPub63 : capPub < 2 ^ 63) (hcapPriv63 : capPriv < 2 ^ 63) (hpub_ne : pubPtr ≠ 0#64) (hpriv_ne : privPtr ≠ 0#64)
    (hr_sp : r.sp = rb0.sp - 0xcf0#64) (hr_19 : r.x19 = a.futPtr) (hr_20 : r.x20 = a.pollSretPtr)
    (hr_22 : r.x22 = BitVec.ofNat 64 capPub) (hr_25 : r.x25 = a.futPtr + 0x4f2#64)
    (hr_26 : r.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r)
    (hok : ∀ idKpFut rId,
      rId.sp = rb0.sp - 0xcf0#64 → rId.x0 = idKpFut → rId.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id →
      rId.x19 = a.futPtr → rId.x20 = a.pollSretPtr → rId.x21 = a.futPtr + 0x390#64 →
      rId.x24 = a.futPtr + 0x2c8#64 → rId.x25 = a.futPtr + 0x4f2#64 →
      rId.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rId.x27 = a.futPtr + 0x398#64 →
      rId.x28 = a.cxPtr → rId.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rId →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64)
        (ctx ∗ regsOwn rId ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
          ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
          OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp) ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
          ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
          BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
          ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
          m.Heap (paO - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 16) (saO - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 16) ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x14b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full futOpk ∗
        ptsToU64 (a.futPtr + 0x500#64) .full vtOpk ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        OptBlockOwn m.Block pubPtr capPub ∗ OptBlockOwn m.Block privPtr capPriv ∗
        CurveKeyPairSerdeResultOwn m.Block (spF + 1008#64) .full (.ok ourOpkKp) ∗
        ptsToUninit spF 0x70 ∗ ptsToU64 (spF + 0x70#64) .full pubPtr ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗
        ptsToU64 (spF + 0x88#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full privPtr ∗ ptsToUninit (spF + 0xd8#64) 0x318 ∗
        ptsToUninit (spF + 0x438#64) 0x848 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paO saO ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  have h490_sp : ptsToUninit (a.futPtr + 0x490#64) 0x61 = (ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x4b0#64) 65) := by
    rw [split_uninit (a.futPtr + 0x490#64) 0x20 65 0x61, show (a.futPtr + 0x490#64) + 0x20#64 = a.futPtr + 0x4b0#64 by bv_omega]
  have hd8_sc : ptsToUninit (spF + 0xd8#64) 0x318 = (ptsToUninit (spF + 0xd8#64) 0x1a8 ∗ ptsToUninit (spF + 0x280#64) 8 ∗ ptsToUninit (spF + 0x288#64) 1 ∗ ptsToUninit (spF + 0x289#64) 0x137 ∗ ptsToUninit (spF + 0x3c0#64) 7 ∗ ptsToUninit (spF + 0x3c7#64) 0x29) := by
    rw [split_uninit (spF + 0xd8#64) 0x1a8 0x170 0x318, show (spF + 0xd8#64) + 0x1a8#64 = spF + 0x280#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x280#64) 8 0x168 0x170, show (spF + 0x280#64) + 8#64 = spF + 0x288#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x288#64) 1 0x167 0x168, show (spF + 0x288#64) + 1#64 = spF + 0x289#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x289#64) 0x137 0x30 0x167, show (spF + 0x289#64) + 0x137#64 = spF + 0x3c0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3c0#64) 7 0x29 0x30, show (spF + 0x3c0#64) + 7#64 = spF + 0x3c7#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq h490_sp]; sep_rw [Entails.of_eq hd8_sc]
  refine reaches_with_mdpSub mdpWin14b8Atom 0x14b8 0 hpl hctx mdpWin14b8Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
  have _ := hcode; have hv84 := hven mdpWin14b8Atom.id 0x84; have hv98 := hven mdpWin14b8Atom.id 0x98; have _ := hv84; have _ := hv98
  have hdup_c : CodeAtomLoaded mdpWin14b8Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8) ∗ ctx ⊢ (CodeAtomLoaded mdpWin14b8Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8) ∗ ctx) ∗ (CodeAtomLoaded mdpWin14b8Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8) ∗ ctx) := Entails.of_eq (AtomSep.pers_dup _)
  refine reaches_apply_sub hdup_c (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_copy_opk_14b8 ctx m a rb0 r spF ourOpkKp ha hsp_lt hspF_al hr_sp hr_19 hr_26 hsimd) fun pc' => ?_
  sym_open_inv as ⟨rK1Pre, hpc', hspK, h19K, h20K, h21K, h22K, h24K, h25K, h26K, h28K, h29K, hsimdK1P⟩; rw [hpc']
  rw [regs_eq_of_fields rK1Pre { rK1Pre with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x22 := BitVec.ofNat 64 capPub, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hspK) (h19 := h19K) (h20 := h20K.trans hr_20) (h21 := h21K) (h22 := h22K.trans hr_22) (h24 := h24K) (h25 := h25K.trans hr_25) (h26 := h26K) (h28 := h28K.trans hr_28) (h29 := h29K.trans hr_29)]; sym_bind_regs rK1Pre'
  refine reaches_cond_dealloc_slot ctx mdpWin14b8Atom 0x14b8 m rK1Pre' spF (spF + 0x70#64) pubPtr capPub paO saO rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8).atomAddr mdpWin14b8Atom.id + 0x88#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
    (fun [_] => by
      dsimp only [OptBlockOwn, ptsToU64]; cases capPub with
      | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
      | succ c =>
        have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 := (cap64_zero_iff hcapPub63).not.mpr (Nat.succ_ne_zero c)
        simp only [Nat.succ_ne_zero, ↓reduceIte]; sym_branch hz
        · exact False.elim (hnz (by simpa using hz))
        · sym_steps; sym_call (liftMdpSymOk mdpWin14b8Atom 0x14b8 (dealloc_no_refund_in_hrm_ctx m pubPtr (c + 1) paO saO hpl hrt_ctx hm)); sym_pack_post)
    fun rK1 hcsK1 => ?_
  have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdK1P hcsK1
  rw [regs_eq_of_fields rK1 { rK1 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsK1.sp_eq) (h19 := hcsK1.x19_eq) (h20 := hcsK1.x20_eq) (h21 := hcsK1.x21_eq) (h24 := hcsK1.x24_eq) (h25 := hcsK1.x25_eq) (h26 := hcsK1.x26_eq) (h28 := hcsK1.x28_eq) (h29 := hcsK1.x29_eq)]
  sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64))]
  sym_step; sym_bind_regs rK2Pre; have hsimdK2P : SimdV10To15Eq rb0 rK2Pre := simdV10To15Eq_upd hsimdK1
  sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm]
  refine reaches_cond_dealloc_slot ctx mdpWin14b8Atom 0x14b8 m rK2Pre spF (spF + 0xd0#64) privPtr capPriv paO saO rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin14b8Atom.id 0x14b8).atomAddr mdpWin14b8Atom.id + 0x21b0#64)
    (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
    (fun [_] => by
      dsimp only [OptBlockOwn, ptsToU64]; cases capPriv with
      | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
      | succ c =>
        have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 := (cap64_zero_iff hcapPriv63).not.mpr (Nat.succ_ne_zero c)
        simp only [Nat.succ_ne_zero, ↓reduceIte]; sym_branch hz
        · exact False.elim (hnz (by simpa using hz))
        · sym_steps; sym_call (liftMdpSymOk mdpWin14b8Atom 0x14b8 (dealloc_no_refund_in_hrm_ctx m privPtr (c + 1) paO saO hpl hrt_ctx hm)); sym_steps; sym_pack_post)
    fun rK2 hcsK2 => ?_
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdK2P hcsK2
  exit_mdp2b_to ctx 0x3668#64
  refine reaches_forget_u64 (spF + 0x70#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hd8_sc.symm]
  refine reaches_merge_uninit (spF + 0xd8#64) 0x318 72 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x360 0x848 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU8, ptsToU64, spF]; sep_frame; exact Entails.rfl)
    (mdp_ppi_dispatch_id_kp_3668 (rb := rK2) (pa := paO) (sa := saO) (futOld := futOpk) (vtOld := vtOpk) m a hpl hctx hs ha hsp0 hf_le (by omega) hpa16 hsa16 hcsK2.sp_eq hcsK2.x19_eq hcsK2.x20_eq hcsK2.x21_eq hcsK2.x24_eq hcsK2.x25_eq hcsK2.x26_eq hcsK2.x27_eq hcsK2.x28_eq hcsK2.x29_eq hsimdK2
      (fun idKpFut rId a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => Reaches.mono_pre (by dsimp only [MdpPpiEnv, ptsToU8, ptsToU64, spF]; sep_perm) (hok idKpFut rId a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))

/-! ## 4. `mdp_ppi_get_opk_0968` & Combined `mdp_ppi_kpk_and_opk_0934` (`+0x0934 -> +0x0748`) -/
set_option maxHeartbeats 400000 in
/-- Verifies `get_pre_key` polling and `PreKeyRecord::key_pair` (`+0x0968 -> +0x0748`, plus `.err -> +0x3558`). -/
theorem mdp_ppi_get_opk_0968 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {opkId : BitVec 32} {opkFut wB0 wD0 : BitVec 64}
    {dqOpk dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chOpk : DirChanges}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : 200000 + sops.keyPollPhys ≤ pa) (hsa : 64 + sops.keyPollSlots ≤ sa)
    (hv_opk : DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx0 : rb.x0 = opkFut)
    (hx1 : rb.x1 = pl.atomAddr getPreKeyFutVtAtom.id) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx21 : rb.x21 = a.futPtr + 0x390#64)
    (hx25 : rb.x25 = a.futPtr + 0x4f2#64) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = a.futPtr + 0x398#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : (evalGetPreKey entries chOpk opkId = none ∨
        ∃ opkRec err, evalGetPreKey entries chOpk opkId = some opkRec ∧
          curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .error err) →
      ∀ paE saE w0 tail40 rErr, pa - sops.keyPollPhys ≤ paE → sa - sops.keyPollSlots ≤ saE →
        tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
        rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 →
        rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
          (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx
            (DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
              openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hok : ∀ opkRec ourOpkKp idKpFut paN saN wB0' wD0' rId,
      evalGetPreKey entries chOpk opkId = some opkRec →
      curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp →
      pa - (200000 + sops.keyPollPhys) ≤ paN → sa - (64 + sops.keyPollSlots) ≤ saN →
      rId.sp = rb0.sp - 0xcf0#64 → rId.x0 = idKpFut →
      rId.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id →
      rId.x19 = a.futPtr → rId.x20 = a.pollSretPtr → rId.x21 = a.futPtr + 0x390#64 →
      rId.x24 = a.futPtr + 0x2c8#64 → rId.x25 = a.futPtr + 0x4f2#64 →
      rId.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rId.x27 = a.futPtr + 0x398#64 →
      rId.x28 = a.cxPtr → rId.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rId →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64)
        (ctx ∗ regsOwn rId ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
          ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
          OptKeyPairAt (a.futPtr + 0x4b0#64) .full (some ourOpkKp) ∗
          ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
          ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
          ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
          BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
          DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
          openatCap ∗ fsEntries dqFs entries ∗
          ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToU64 (spF + 0xb0#64) .full wB0' ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToU64 (spF + 0xd0#64) .full wD0' ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paN saN ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0968#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x61 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full opkFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
        DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have haa0_al : (spF + 0xaa0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have haa0_56 : (spF + 0xaa0#64).toNat + 56 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 16 ≤ 132608 ∧ VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 16 ≤ 32 := by
    unfold VerifiedLibraries.Mallocng.Pure.mallocPhysCost VerifiedLibraries.Mallocng.Pure.mallocSlotsCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
    simp only [show 16 < 131052 by omega, ↓reduceIte]; exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by omega), by omega⟩
  have hsp_lo : ptsToUninit spF 0x90 = (ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 0x70 0x20 0x90, split_uninit (spF + 0x70#64) 8 0x18 0x20, show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega, split_uninit (spF + 0x78#64) 0x10 8 0x18, show (spF + 0x78#64) + 0x10#64 = spF + 0x88#64 by bv_omega]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 = (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 0x3f0#64) 72 ∗ ptsToUninit (spF + 0x438#64) 0x508 ∗ ptsToUninit (spF + 0x940#64) 56 ∗ ptsToUninit (spF + 0x978#64) 0x128 ∗ ptsToUninit (spF + 0xaa0#64) 56 ∗ ptsToUninit (spF + 0xad8#64) 0x1a8) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 0x3f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x3f0#64) 72 0x848 0x890, show (spF + 0x3f0#64) + 72#64 = spF + 0x438#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x438#64) 0x508 0x340 0x848, show (spF + 0x438#64) + 0x508#64 = spF + 0x940#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x940#64) 56 0x308 0x340, show (spF + 0x940#64) + 56#64 = spF + 0x978#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x978#64) 0x128 0x1e0 0x308, show (spF + 0x978#64) + 0x128#64 = spF + 0xaa0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0xaa0#64) 56 0x1a8 0x1e0, show (spF + 0xaa0#64) + 56#64 = spF + 0xad8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hd8_sp]
  refine reaches_with_fut_vt hs.vt_get_opk (hk := ?_); dsimp only
  refine reaches_with_mdpSub mdpWin0968Atom 0x0968 0 hpl hctx mdpWin0968Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb { rb with sp := spF, x0 := opkFut, x1 := pl.atomAddr getPreKeyFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollO
  have hsimdPO : SimdV10To15Eq rb0 rPollO := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollO) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0968Atom.id 0x0968).atomAddr mdpWin0968Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.poll_get_opk_ok (spF + 0xaa0#64) opkFut a.preKeyStorePtr opkId dqOpk dqFs entries chOpk pa sa)) hspF_al rfl (by dsimp [getPreKeyPollSpec]; omega)
    (by rw [show rPollO.sp = spF from rfl]; dsimp only [getPreKeyPollSpec]; rw [pure_eq_emp ⟨rfl, rfl, haa0_al, haa0_56, hv_opk, by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rO2 hcsO2 => ?_
  rw [show rPollO.sp = spF from rfl]; dsimp only [getPreKeyPollSpec]; sym_open_inv as ⟨paO, saO, hpaO, hsaO⟩
  have hsimdO2 : SimdV10To15Eq rb0 rO2 := simdV10To15Eq_step hsimdPO hcsO2
  refine reaches_bupd_sub (boxedFut16Id_to_raw m.Block opkFut a.preKeyStorePtr opkId 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rO2 { rO2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsO2.sp_eq) (h19 := hcsO2.x19_eq) (h20 := hcsO2.x20_eq) (h21 := hcsO2.x21_eq) (h25 := hcsO2.x25_eq) (h26 := hcsO2.x26_eq) (h27 := hcsO2.x27_eq) (h28 := hcsO2.x28_eq) (h29 := hcsO2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  cases hopk : evalGetPreKey entries chOpk opkId with
  | none =>
    dsimp only [PollReadyPreKeyResultOwn]; sym_open_inv as ⟨_⟩
    refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 0xaa0#64) + 8#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    have h40_sp := split_tail40_words5 (((spF + 0xaa0#64) + 8#64) + 8#64) hl40
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp; sep_rw [Entails.of_eq h40_sp]
    sym_steps; sym_bind_regs rToDb8; exit_mdp2b_to ctx 0x0db8#64
    refine reaches_with_fut_vt hs.vt_get_opk (hk := ?_); dsimp only
    refine reaches_with_mdpSub mdpWin0db8Atom 0x0db8 0 hpl hctx mdpWin0db8Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeD hvenD => ?_
    have _ := hcodeD; have hv50 := hvenD mdpWin0db8Atom.id 0x50; have _ := hv50
    sym_steps to 0x34; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdO2)
    refine reaches_step_sub ctx mdpWin0db8Atom 0x0db8 rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0db8Atom.id 0x0db8).atomAddr mdpWin0db8Atom.id + 0x40#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x3c; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0db8Atom.id 0x0db8).atomAddr mdpWin0db8Atom.id + 0x40#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := opkFut, x22 := vecNoneNicheWord, x23 := word64OfBytesLE bs40 0, x24 := pl.atomAddr getPreKeyFutVtAtom.id, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps; sym_call (liftMdpSymOk mdpWin0db8Atom 0x0db8 (dealloc_no_refund_in_hrm_ctx m opkFut 16 paO saO hpl hrt_ctx hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_bind_regs rTo1428; exit_mdp2b_to ctx 0x1428#64
    sep_rw [Entails.of_eq h40_sp.symm]
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (bs40.drop 8) 0) (a.futPtr + 0x398#64)).symm]
    sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (bs40.drop 32) 0) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin1428Atom 0x1428 0 hpl hctx mdpWin1428Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode4 _ => ?_
    have _ := hcode4; sym_steps; sym_bind_regs rE; have hsimdE : SimdV10To15Eq rb0 rE := simdV10To15Eq_upd hsimdF
    exit_mdp2b_to ctx 0x15b0#64
    refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 8 0x61 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x70#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xaa0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xaa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 0xab0#64) 40 hl40 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 0x318 72 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x360 0x508 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x868 56 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x8a0 0x128 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9c8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d0 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x9d8 40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0xa00 0x1a8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by dsimp only [MdpPpiStackErrOwn, PollReadyVecResultOwn, ptsToU64, spF]; sep_frame)
      (mdp_ppi_err_drop_kem_15b0 (rb := rE) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdE (hcont_err (Or.inl hopk) paO saO wSpe bs40 · hpaO hsaO hl40))
  | some opkRec =>
    dsimp only [PollReadyPreKeyResultOwn, PreKeyRecordOwn]; sym_open_inv as ⟨pad4Opk, _, hl4Opk⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0xaa0#64) opkRec.preKey.publicKey) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
    refine reaches_apply_sub (unpack_vecU8_full m.Block ((spF + 0xaa0#64) + 24#64) opkRec.preKey.privateKey) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
    let idBs8 := leBytes32 opkRec.preKey.id ++ pad4Opk
    let wId8 := word64OfBytesLE idBs8 0
    have hid8_eq : leBytes64 wId8 = idBs8 := by
      dsimp only [wId8]; rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := idBs8) (off := 0) (by simp [idBs8, hl4Opk])]; simp [idBs8, hl4Opk]
    have hid8_jn : (ptsToU32 ((spF + 0xaa0#64) + 48#64) .full opkRec.preKey.id ∗ ptsTo ((spF + 0xaa0#64) + 52#64) .full pad4Opk) = ptsToU64 (spF + 0xad0#64) .full wId8 := by
      have hp := (ptsTo_append (addr := (spF + 0xaa0#64) + 48#64) (dq := .full) (bs1 := leBytes32 opkRec.preKey.id) (bs2 := pad4Opk) (by simp [hl4Opk])).symm
      dsimp only [ptsToU32, ptsToU64]; rw [hid8_eq]; simpa only [show (leBytes32 opkRec.preKey.id).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
    sep_rw [Entails.of_eq hid8_jn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
    sym_steps; sym_branch hbr2; swap
    · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
    · sym_bind_regs rToDb8; exit_mdp2b_to ctx 0x0db8#64
      refine reaches_with_fut_vt hs.vt_get_opk (hk := ?_); dsimp only
      refine reaches_with_mdpSub mdpWin0db8Atom 0x0db8 0 hpl hctx mdpWin0db8Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeD hvenD => ?_
      have _ := hcodeD; have hv50 := hvenD mdpWin0db8Atom.id 0x50; have hv90 := hvenD mdpWin0db8Atom.id 0x90; have _ := hv50; have _ := hv90
      sym_steps to 0x34; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdO2)
      refine reaches_step_sub ctx mdpWin0db8Atom 0x0db8 rPreD spF rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0db8Atom.id 0x0db8).atomAddr mdpWin0db8Atom.id + 0x40#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by
          sym_branch hdz
          · sym_pack_post
          · sym_steps to 0x3c; sym_step; sym_bind_regs rCD
            refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0db8Atom.id 0x0db8).atomAddr mdpWin0db8Atom.id + 0x40#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
            rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
        fun rD hcsD => ?_
      have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
      rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := opkFut, x22 := BitVec.ofNat 64 capPub, x23 := BitVec.ofNat 64 opkRec.preKey.publicKey.length, x24 := pl.atomAddr getPreKeyFutVtAtom.id, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := BitVec.ofNat 64 opkRec.preKey.privateKey.length, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
      have hfree_rem : m.freeStackNeed ≤ rem := by omega
      sym_steps; sym_call (liftMdpSymOk mdpWin0db8Atom 0x0db8 (dealloc_no_refund_in_hrm_ctx m opkFut 16 paO saO hpl hrt_ctx hm))
      sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
      sym_steps; sym_branch hbr1
      · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
      · sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0x88#64) (BitVec.ofNat 64 capPriv) (a.futPtr + 0x398#64)).symm]
        sep_rw [Entails.of_eq (RatchetClone0.ptsToU64_pair_eq (spF + 0xb0#64) wId8 (a.futPtr + 0x390#64)).symm]
        have h940_sp : ptsToUninit (spF + 0x940#64) 56 = (ptsToUninit (spF + 0x940#64) 8 ∗ ptsToUninit (spF + 0x948#64) 8 ∗ ptsToUninit (spF + 0x950#64) 8 ∗ ptsToUninit (spF + 0x958#64) 8 ∗ ptsToUninit (spF + 0x960#64) 8 ∗ ptsToUninit (spF + 0x968#64) 8 ∗ ptsToUninit (spF + 0x970#64) 8) := by
          rw [split_uninit (spF + 0x940#64) 8 48 56, show (spF + 0x940#64) + 8#64 = spF + 0x948#64 by bv_omega, split_uninit (spF + 0x948#64) 8 40 48, show (spF + 0x948#64) + 8#64 = spF + 0x950#64 by bv_omega, split_uninit (spF + 0x950#64) 8 32 40, show (spF + 0x950#64) + 8#64 = spF + 0x958#64 by bv_omega, split_uninit (spF + 0x958#64) 8 24 32, show (spF + 0x958#64) + 8#64 = spF + 0x960#64 by bv_omega, split_uninit (spF + 0x960#64) 8 16 24, show (spF + 0x960#64) + 8#64 = spF + 0x968#64 by bv_omega, split_uninit (spF + 0x968#64) 8 8 16, show (spF + 0x968#64) + 8#64 = spF + 0x970#64 by bv_omega]
        sep_rw [Entails.of_eq h940_sp]
        sym_steps to 0x90
        have hwId8_rw : ptsTo (spF + 2416#64) .full (leBytes64 wId8) = ptsTo ((spF + 2368#64) + 48#64) .full (leBytes32 opkRec.preKey.id ++ pad4Opk) := by
          rw [hid8_eq]; dsimp only [idBs8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [Entails.of_eq hwId8_rw]
        refine reaches_apply_sub (preKeyRecord_borrow_half m.Block (spF + 2368#64) (by bv_omega) hl4Opk hpub_le hcapPub63 hpub_ne hpub_bnd hpriv_le hcapPriv63 hpriv_ne hpriv_bnd) (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        have h3f0_72 : (spF + 1008#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
        have hst_pkr : pops.callStack ≤ rem := by omega
        sym_call (liftMdpSymOk mdpWin0db8Atom 0x0db8 (hp.pre_key_record_kp_ok (spF + 1008#64) (spF + 2368#64) (.own Qp.half) opkRec.preKey.publicKey opkRec.preKey.privateKey opkRec.preKey.id))
        sym_bind_regs rKp; have _ := ‹CalleeSavedPreserved _ _›; have hsimdKp : SimdV10To15Eq rb0 rKp := simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdF) ‹CalleeSavedPreserved _ _›)
        refine reaches_preKeyRecord_unborrow m.Block (spF + 2368#64) hl4Opk hpub_le hpub_bnd hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0xaa0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xaa8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xab0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xab8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xac0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xac8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xad0#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x438#64) 0x508 56 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x540 0x128 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x668 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x670 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x678 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x680 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x688 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x690 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x698 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x438#64) 0x6a0 0x1a8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        cases hdec : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with
        | error err =>
          dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7E, tail16E, h3f0_b, hl7E, hl16E⟩
          have hrepack_err : (ptsToU8 (spF + 1008#64) .full 1#8 ∗ ptsTo ((spF + 1008#64) + 1#64) .full pad7E ∗ LibsignalBinary.Proofs.Protocol.DefsLayout.SignalProtocolErrorOwn m.Block ((spF + 1008#64) + 8#64) .full err ∗ ptsTo ((spF + 1008#64) + 56#64) .full tail16E) ⊢ CurveKeyPairSerdeResultOwn m.Block (spF + 1008#64) .full (.error err) := by
            unfold CurveKeyPairSerdeResultOwn; refine Entails.trans ?_ (sepExists_intro _ pad7E); refine Entails.trans ?_ (sepExists_intro _ tail16E); rw [pure_eq_emp ⟨h3f0_b, hl7E, hl16E⟩, emp_sepConj]; exact Entails.rfl
          sym_steps; sym_bind_regs rToE58; exit_mdp2b_to ctx 0x0e58#64
          refine reaches_apply_sub hrepack_err (by dsimp only [ptsToU8, spF]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; refine Entails.trans (by sep_frame; try exact Entails.rfl) (sepConj_elim_left _ _))
            (mdp_ppi_opk_err_0e58 (Frame := DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (r := rToE58) (futOpk := opkFut) (vtOpk := pl.atomAddr getPreKeyFutVtAtom.id) (wB0 := wId8) (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (err := err) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hcapPub63 hcapPriv63 hpub_ne hpriv_ne rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdKp)
              (fun w0 t40 rErr ht40 => hcont_err (Or.inr ⟨opkRec, err, hopk, hdec⟩) paO saO w0 t40 rErr hpaO hsaO ht40))
        | ok ourOpkKp =>
          dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7Ok, h3f0_b, hl7Ok⟩
          have hrepack_ok : (ptsToU8 (spF + 1008#64) .full 0#8 ∗ KeyPairAt ((spF + 1008#64) + 1#64) .full ourOpkKp ∗ ptsTo ((spF + 1008#64) + 65#64) .full pad7Ok) ⊢ CurveKeyPairSerdeResultOwn m.Block (spF + 1008#64) .full (.ok ourOpkKp) := by
            unfold CurveKeyPairSerdeResultOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Ok); rw [pure_eq_emp ⟨h3f0_b, hl7Ok⟩, emp_sepConj]; exact Entails.rfl
          sym_steps; sym_bind_regs rTo14b8; exit_mdp2b_to ctx 0x14b8#64
          refine reaches_apply_sub hrepack_ok (by dsimp only [ptsToU8, spF]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [ptsToU64, spF]; refine Entails.trans (by sep_frame; try exact Entails.rfl) (sepConj_elim_left _ _))
            (mdp_ppi_opk_ok_14b8 (Frame := DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (r := rTo14b8) (futOpk := opkFut) (vtOpk := pl.atomAddr getPreKeyFutVtAtom.id) (wB0 := wId8) (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hs ha hsp0 hf_le (by omega) (by omega) (by omega) hcapPub63 hcapPriv63 hpub_ne hpriv_ne rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdKp)
              (fun idKpFut rId a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => Reaches.mono_pre (by sep_perm) (hok opkRec ourOpkKp idKpFut (paO - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 16) (saO - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 16) wId8 privPtr rId hopk hdec (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2d
