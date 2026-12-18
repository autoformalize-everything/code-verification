/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProtoFindRecvChainIdxDecomp
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RatchetState::find_receiver_chain_index` & Slice Helpers (`Protocol.DoubleRatchet1a`)

Shared Double Ratchet result envelopes (`FindRecvChainKeyResultOwn`, `ConsumeMessageKeyResultOwn`),
`protoChainSliceOwn_split`, and `0-sorry` proof for `RatchetState::find_receiver_chain_index`
(`P113`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent
  Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  sepExists_intro pure_sepConj_intro_left emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  pers_dup bupd_intro
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.LibsignalSession (
  PublicKey ChainKey ReceiverChain SignalProtocolError
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolMergedRoCtx
  maxLogLevelFilterSym subtleBlackBoxDalekSym ro_alias_cst16_off1a0
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolFindRecvChainCst8Ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec publicKeyEqSym publicKeyDeserializeSym
  publicKeyEqSpec CurvePubKeyResultOwn publicKeyDeserializeSpec
  public_key_eq_sym_ok public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
  cst16_off1a0Atom cst16_off1b0Atom cst8_off38Atom
)
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallOk_conseq_bupd_ctx calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16 irFnOkWith_abi3
)
open GeneratedLean.VDec.ProtoFindRecvChainIdxDecomp (
  protoFindRecvChainIdxMachCFG protoFindRecvChainIdxHints protoFindRecvChainIdxIR
  protoFindRecvChainIdx_decompiled protoFindRecvChainIdx_all64
  protoFindRecvChainIdx_ir_0 protoFindRecvChainIdx_ir_1 protoFindRecvChainIdx_ir_2
  protoFindRecvChainIdx_ir_3 protoFindRecvChainIdx_ir_4 protoFindRecvChainIdx_ir_7
  protoFindRecvChainIdx_ir_8
)

abbrev findRecvChainIdxAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom

abbrev ratchetFindRecvChainKeyAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom

abbrev ratchetConsumeMessageKeyAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
#derive_code_word_tree ratchetConsumeMessageKeyAtom

@[expose] def ratchetFindRecvChainKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key"

@[expose] def ratchetConsumeMessageKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key"

/-! ## 1. Double Ratchet Result Envelopes (`rfl`-Aligned with `Cli`) -/

/-- `40 = 0x28`-byte `Result<Option<ChainKey>, InvalidSessionError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.FindRecvChainKeyResultOwn`). -/
@[expose] def FindRecvChainKeyResultOwn (sretPtr : BitVec 64)
    (res : Option (Option ChainKey)) : SepProp :=
  match res with
  | some none =>
    ∃ₛ tail36 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ tail36.length = 36⌝ ∗
      ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full tail36
  | some (some ck) =>
    ⌜sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToU32 sretPtr .full 1#32 ∗
    ChainKeyAt (sretPtr + 4#64) .full ck
  | none =>
    ∃ₛ pad4 tail16 : List (BitVec 8), ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16 ∧
        sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU32 sretPtr .full 2#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full sPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (sretPtr + 24#64) .full tail16 ∗
      ptsTo sPtr .discarded sBs

/-- `88 = 0x58`-byte `Result<MessageKeyGenerator, SignalProtocolError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.ConsumeMessageKeyResultOwn`). -/
@[expose] def ConsumeMessageKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError MessageKeyGenVal) : SepProp :=
  match res with
  | .ok v => MessageKeyGenValOwn block sretPtr dq v
  | .error err =>
    ∃ₛ pad4 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        pad4.length = 4 ∧ tail32.length = 32⌝ ∗
      ptsToU32 sretPtr dq 2#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail32

/-! ## 2. Pure & Spatial Slice Helpers -/

theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, hbs⟩⟩
  have ht : bs.take 32 = bs := List.take_of_length_le (by omega)
  simp [PublicKey.serialize, PublicKey.deserialize, List.Vector.toList, hbs, ht]

theorem protoChainSliceOwn_split (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chs : List ProtoChainData) :
    ∀ (basePtr : BitVec 64) (idx : Nat) (ch : ProtoChainData),
      chs[idx]? = some ch →
      ProtoChainSliceOwn block basePtr dq chs =
        (ProtoChainSliceOwn block basePtr dq (chs.take idx) ∗
          ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * idx)) dq ch ∗
          ProtoChainSliceOwn block (basePtr + BitVec.ofNat 64 (104 * (idx + 1))) dq
            (chs.drop (idx + 1))) := by
  induction chs with
  | nil =>
    intro _ _ _ h
    simp at h
  | cons c cs ih =>
    intro basePtr idx ch h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have ha0 : basePtr + BitVec.ofNat 64 (104 * 0) = basePtr := by bv_omega
      have ha01 : basePtr + BitVec.ofNat 64 (104 * (0 + 1)) = basePtr + 104#64 := by bv_omega
      rw [ha0, ha01]
      simp only [List.take, List.drop, ProtoChainSliceOwn, emp_sepConj]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.drop_succ_cons, ProtoChainSliceOwn]
      rw [ih (basePtr + 104#64) k ch h]
      have ha1 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * k) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1)) := by bv_omega
      have ha2 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * (k + 1)) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1 + 1)) := by bv_omega
      rw [ha1, ha2]
      simp only [sepConj_assoc]

@[expose] def findIdxFrom {α : Type} (p : α → Bool) : Nat → List α → Option Nat
  | _, [] => none
  | idx, x :: xs => if p x then some idx else findIdxFrom p (idx + 1) xs

theorem findIdxFrom_eq_go {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (idx : Nat), findIdxFrom p idx xs = List.findIdx?.go p xs idx
  | [], _ => rfl
  | x :: xs, idx => by
    simp only [findIdxFrom, List.findIdx?.go]
    split
    · rfl
    · exact findIdxFrom_eq_go p xs (idx + 1)

theorem findIdxFrom_zero {α : Type} (p : α → Bool) (xs : List α) :
    findIdxFrom p 0 xs = xs.findIdx? p :=
  findIdxFrom_eq_go p xs 0

theorem findIdx_lt_length {α : Type} {p : α → Bool} {xs : List α} {idx : Nat}
    (h : xs.findIdx? p = some idx) : idx < xs.length :=
  (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1

private theorem mul104_ofNat_eq (n : Nat) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * n) := by
  show BitVec.ofNat 64 n * 104#64 = BitVec.ofNat 64 (104 * n); bv_omega

private theorem orr1_eq_add1 {p : BitVec 64} (hal : p.toNat % 8 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hlt := p.isLt
  have hadd_tn : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  ext i hi; rw [BitVec.getElem_or]
  simp only [BitVec.getElem_eq_testBit_toNat, hadd_tn, show (1#64 : BitVec 64).toNat = 1 from rfl]
  cases i with
  | zero => simp [show p.toNat % 2 = 0 by omega, show (p.toNat + 1) % 2 = 1 by omega]
  | succ j => simp [Nat.testBit_succ, show (p.toNat + 1) / 2 = p.toNat / 2 by omega]

theorem intro_ro_atom {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) := by
  have hbnd : RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ RODataAtomLoaded atom pl :=
    AtomSep.assert_pure_left (roDataAtomLoaded_bounds atom pl)
  have hpts : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) hnorel hlen
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

/-! ## 3. `RatchetState::find_receiver_chain_index` (`P113`, `0x265618`, `79i`) -/

@[expose] def FindIdxRetRegs (rb' : MachineRegs) (res : Option Nat) : Prop :=
  match res with
  | some idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx
  | none => rb'.x0 = 0#64

/-- `RatchetState::find_receiver_chain_index(bufPtr @ x0, len @ x1, theirEkPtr @ x2)`
returning `Option<usize>` in `(x0, x1)`. -/
@[expose] def findReceiverChainIndexSpec (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 rcs.length ∧ rb.x2 = theirEkPtr ∧
      104 * rcs.length < 2 ^ 63 ∧
      (rcs.length = 0 ∨ bufPtr.toNat + 104 * rcs.length ≤ 2 ^ 64)⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ rb' =>
    ⌜FindIdxRetRegs rb' (rcs.findIdx? (fun c => c.senderRatchetKey == theirEk))⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
    PublicKeyAt theirEkPtr dqEk theirEk

#derive_abi_frames findReceiverChainIndexSpec

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem ptsTo_to_uninit {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact AtomSep.ptsTo_uninit_of_full p bs

private def findIdxCallees (pl : LinkPlacement) (dqRs dqEk : Dfrac)
    (theirEkPtr : BitVec 64) (theirEk : PublicKey) : VDec.IR.CalleeEnv :=
  calleeEnvOfList pl protoFindRecvChainIdxMachCFG.symSigs [
    fun s => ∃ sretPtr slicePtr bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqRs bs),
    fun _ => False,
    fun s => ∃ ptrA pkA, s = abiCallSpec 2 1 (publicKeyEqSpec ptrA theirEkPtr .full dqEk pkA theirEk)
  ]

/-- `RatchetState::find_receiver_chain_index` (`P113`) satisfies `findReceiverChainIndexSpec`,
parameterized over the two `CoreCurve` callees (`publicKeyEqSym`, `publicKeyDeserializeSym`). -/
theorem find_receiver_chain_index_of_curve {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hpkEq : ∀ ptrA ptrB dqA dqB pkA pkB,
      AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
        (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB))
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk) := by
  have hcode : ctx ⊢ CodeAtomLoaded findRecvChainIdxAtom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off1a0 hpl))
  have hro1b0 : ctx ⊢ RODataAtomLoaded cst16_off1b0Atom pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have hro38 : ctx ⊢ ProtocolFindRecvChainCst8Ctx pl :=
    Entails.trans hfind (by unfold ProtocolFindRecvChainCtx; sep_cancel)
  have h1a0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes :=
    Entails.trans hro1a0 (roDataAtomLoaded_noRelocs rfl (by decide))
  have h1b0_pts : ctx ⊢ ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes :=
    Entails.trans hro1b0 (roDataAtomLoaded_noRelocs rfl (by decide))
  let roCtx : SepProp :=
    ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
    ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
    ProtocolFindRecvChainCst8Ctx pl
  have hro_ctx : ctx ⊢ roCtx :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (AtomSep.sepConj_mono h1a0_pts (Entails.trans (Entails.of_eq (pers_dup ctx))
        (AtomSep.sepConj_mono h1b0_pts hro38)))
  let spec := findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk
  let specC : AbiSpec :=
    { stackNeed := spec.stackNeed, pre := fun rb => roCtx ∗ spec.pre rb, post := fun rb rb' => |==> spec.post rb rb' }
  have hnoVen : ∀ r, r ∈ findRecvChainIdxAtom.relocs →
      r.kind = Obj.RelocKind.call26 ∨ r.kind = Obj.RelocKind.jump26 →
      pl.veneerAt findRecvChainIdxAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers findRecvChainIdxAtom.id r.offset
  have hcallees : VDec.Lift.CalleeAbiEnv onExit findRecvChainIdxAtom pl ctx 80
      protoFindRecvChainIdxMachCFG.symSigs (findIdxCallees pl dqRs dqEk theirEkPtr theirEk)
      protoFindRecvChainIdxMachCFG.sretSyms := by
    refine calleeAbiEnv_ofList fun i _ h => ?_
    match i with
    | 0 => cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨sp, sl, bs, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeyDeserializeSpec]; omega, hpkDeser sp sl dqRs bs⟩
    | 1 => cases h; exact calleeEntryOk_data
    | 2 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨pA, pkA, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeyEqSpec]; omega, hpkEq pA theirEkPtr .full dqEk pkA theirEk⟩
    | _ + 3 => simp at h
  have hsym3 : (findIdxCallees pl dqRs dqEk theirEkPtr theirEk).symAddr 3 = pl.atomAddr cst16_off1a0Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, cst16_off1a0Atom]
  have hsym4 : (findIdxCallees pl dqRs dqEk theirEkPtr theirEk).symAddr 4 = pl.atomAddr cst16_off1b0Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, cst16_off1b0Atom]
  have hsym5 : (findIdxCallees pl dqRs dqEk theirEkPtr theirEk).symAddr 5 = pl.atomAddr cst8_off38Atom.id := by
    simp [findIdxCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, protoFindRecvChainIdxMachCFG, cst8_off38Atom]
  refine abiCallOk_conseq_bupd_ctx (spec := specC) (Nat.le_refl _)
    (fun _ => Entails.trans (sepConj_mono_left _ hro_ctx) Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    findRecvChainIdxAtom protoFindRecvChainIdxMachCFG protoFindRecvChainIdxHints protoFindRecvChainIdxIR
    (findIdxCallees pl dqRs dqEk theirEkPtr theirEk) specC 3 2 80 hcode
    protoFindRecvChainIdx_decompiled protoFindRecvChainIdx_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abi3 fun ab a0 a1 a2 hab => ?_
  rw [show VDec.IR.allocasUninit ab protoFindRecvChainIdxIR.allocas 0 =
    ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp from rfl]
  have hab0_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64 := Nat.le_trans (hab.1 0 192 rfl).2 (by decide)
  have hab0_al : (ab 0).toNat % 16 = 0 := hab.2 0 0 rfl
  conv => enter [7]; dsimp only [specC, spec, findReceiverChainIndexSpec, roCtx]
  ir_pure_left ⟨hx0, hx1, hx2, h104, hbufOr⟩
  subst a0 a1 a2
  ir_blk protoFindRecvChainIdx_ir_0
  ir_undef u0
  cases rcs with
  | nil =>
    simp only [List.length_nil]
    ir_branch hz; swap; · exfalso; revert hz; decide
    ir_blk protoFindRecvChainIdx_ir_7
    ir_blk protoFindRecvChainIdx_ir_8
    dsimp only [VDec.Lift.abiCallPost, specC, spec, findReceiverChainIndexSpec, List.findIdx?_nil, FindIdxRetRegs]
    refine Entails.trans (by sep_cancel : _ ⊢
      ((ProtoChainSliceOwn block bufPtr dqRs ([].map .ofReceiverChain) ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗ (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp)))
      (sepConj_mono_left _ (Entails.trans ?_ (bupd_intro _)))
    exact pure_sepConj_intro_left rfl Entails.rfl
  | cons rc rest =>
    have hlen_ne0 : BitVec.ofNat 64 (rc :: rest).length ≠ 0#64 := by simp only [List.length_cons] at h104 ⊢; bv_omega
    ir_branch hz; · exfalso; exact hlen_ne0 (by simpa [beq_iff_eq] using hz)
    have hab0_sp1 : ptsToUninit (ab 0) 192 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 160) := by
      conv_lhs =>
        rw [show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide),
            show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
      simp only [sepConj_assoc]
    ir_sep_rw [hab0_sp1]
    dsimp only [ProtocolFindRecvChainCst8Ctx]
    ir_exists bs38; ir_pure_left hbs38
    ir_blk protoFindRecvChainIdx_ir_1
    have hf_ab32 : (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE cst16_off1b0Atom.bytes 0)) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE cst16_off1a0Atom.bytes 0)) ∗
        ptsToUninit (ab 0 + 32#64) 160) ⊢ |==> ptsToUninit (ab 0) 192 := by
      sep_rw [ptsTo_to_uninit (p := ab 0) (bs := leBytes128 (word128OfBytesLE cst16_off1b0Atom.bytes 0)) (n := 16) (AtomSep.Pure.leBytes128_length _),
              ptsTo_to_uninit (p := ab 0 + 16#64) (bs := leBytes128 (word128OfBytesLE cst16_off1a0Atom.bytes 0)) (n := 16) (AtomSep.Pure.leBytes128_length _)]
      refine Entails.trans ?_ (bupd_intro _)
      rw [hab0_sp1]; sep_cancel
    ir_sep_apply hf_ab32
    have horr : ((ab 0 + BitVec.ofInt 64 40) ||| 1#64) = ab 0 + 41#64 := by
      change ((ab 0 + 40#64) ||| 1#64) = ab 0 + 41#64
      rw [orr1_eq_add1 (by bv_omega)]; bv_omega
    rw [horr, mul104_ofNat_eq]
    have hcurBnd : bufPtr.toNat + 104 * (rc :: rest).length ≤ 2 ^ 64 := hbufOr.resolve_left (by simp)
    let roCtxBs : SepProp :=
      ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
      ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
      ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded bs38
    have hret_post : ∀ (tag idxV : BitVec 64) (res : Option Nat),
        (match res with | some i => tag = 1#64 ∧ idxV = BitVec.ofNat 64 i | none => tag = 0#64) →
        res = (rc :: rest).findIdx? (fun c => c.senderRatchetKey == theirEk) →
        IRReaches protoFindRecvChainIdxIR (findIdxCallees pl dqRs dqEk theirEkPtr theirEk) ab
          (fun rv => VDec.Lift.abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (rc :: rest).length), .i64 theirEkPtr] 2 rv ∗
            ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp)
          8 [.i64 tag, .i64 idxV]
          (ProtoChainSliceOwn block bufPtr dqRs ((rc :: rest).map .ofReceiverChain) ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ roCtxBs)
          (tailPost := VDec.Lift.abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (rc :: rest).length), .i64 theirEkPtr] 2) := by
      intro tag idxV res htag hres
      ir_blk protoFindRecvChainIdx_ir_8
      dsimp only [VDec.Lift.abiCallPost, specC, spec, findReceiverChainIndexSpec, FindIdxRetRegs]
      rw [← hres]
      refine Entails.trans (by sep_cancel : _ ⊢
        ((ProtoChainSliceOwn block bufPtr dqRs ((rc :: rest).map .ofReceiverChain) ∗ PublicKeyAt theirEkPtr dqEk theirEk) ∗
          (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp))) (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (bupd_intro _)
      exact pure_sepConj_intro_left (by cases res <;> simpa using htag) Entails.rfl
    have hab0_sp2 : ptsToUninit (ab 0) 192 =
        (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 40#64) 40 ∗ ptsToUninit (ab 0 + 80#64) 32 ∗ ptsToUninit (ab 0 + 112#64) 80) := by
      conv_lhs =>
        rw [show (192 : Nat) = 112 + 80 from rfl, ptsToUninit_add (by decide),
            show (112 : Nat) = 80 + 32 from rfl, ptsToUninit_add (by decide),
            show (80 : Nat) = 40 + 40 from rfl, ptsToUninit_add (by decide)]
      simp only [sepConj_assoc]
    have hloop : ∀ (rem : List ReceiverChain) (idx : Nat) (curPtr : BitVec 64)
        (v6 v7 v8 : BitVec 64) (d8 : BitVec 128) (Frame : SepProp),
        rem ≠ [] →
        104 * (idx + rem.length) < 2 ^ 63 →
        curPtr.toNat + 104 * rem.length ≤ 2 ^ 64 →
        findIdxFrom (fun c => c.senderRatchetKey == theirEk) idx rem =
          (rc :: rest).findIdx? (fun c => c.senderRatchetKey == theirEk) →
        (ProtoChainSliceOwn block curPtr dqRs (rem.map .ofReceiverChain) ∗ Frame ⊢
          ProtoChainSliceOwn block bufPtr dqRs ((rc :: rest).map .ofReceiverChain)) →
        IRReaches protoFindRecvChainIdxIR (findIdxCallees pl dqRs dqEk theirEkPtr theirEk) ab
          (fun rv => VDec.Lift.abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (rc :: rest).length), .i64 theirEkPtr] 2 rv ∗
            ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ emp)
          4 [.i64 (curPtr + 16#64), .i64 (ab 0 + 41#64), .i64 theirEkPtr, .i64 1#64,
             .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 (104 * rem.length)),
             .i64 v6, .i64 v7, .i64 v8, .v128 d8]
          (ProtoChainSliceOwn block curPtr dqRs (rem.map .ofReceiverChain) ∗ Frame ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 1) 1 ∗ roCtxBs)
          (tailPost := VDec.Lift.abiCallPost specC [.i64 bufPtr, .i64 (BitVec.ofNat 64 (rc :: rest).length), .i64 theirEkPtr] 2) := by
      intro rem
      induction rem with
      | nil => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
      | cons hd tl ih =>
        intro idx curPtr v6 v7 v8 d8 Frame _ h104_r hcur_r hfind_eq hframe
        simp only [List.map_cons, ProtoChainSliceOwn]
        have hunf_hd : ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) =
            (⌜curPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
              (∃ₛ cap : Nat, ∃ₛ pBuf : BitVec 64,
                ⌜curPtr.toNat + 24 ≤ 2 ^ 64 ∧ hd.senderRatchetKey.serialize.length ≤ cap ∧
                  cap < 2 ^ 63 ∧ pBuf ≠ 0#64 ∧ pBuf.toNat + cap ≤ 2 ^ 64⌝ ∗
                ptsToU64 curPtr dqRs (BitVec.ofNat 64 cap) ∗
                ptsToU64 (curPtr + 8#64) dqRs pBuf ∗
                ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
                if cap = 0 then emp
                else ptsTo pBuf dqRs hd.senderRatchetKey.serialize ∗
                  if dqRs = .full then
                    ptsToUninit (pBuf + BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) (cap - hd.senderRatchetKey.serialize.length) ∗
                    block pBuf cap
                  else emp) ∗
              RustVecU8Own block (curPtr + 24#64) dqRs [] ∗
              DefsLayout.VecProtoMessageKeyOwn block (curPtr + 48#64) dqRs (hd.messageKeys.map .ofGenerator) ∗
              DefsLayout.OptProtoChainKeyOwn block (curPtr + 72#64) dqRs (hd.chainKey.map .ofChainKey)) := rfl
        ir_sep_rw [hunf_hd]
        ir_pure_left hcur104
        ir_exists pkCap; ir_exists pkBuf; ir_pure_left ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩
        have hser33 : hd.senderRatchetKey.serialize.length = 33 := by
          rcases hd.senderRatchetKey with ⟨⟨bs, hbs⟩⟩; simp [PublicKey.serialize, hbs]
        have hpkCap_nz : pkCap ≠ 0 := by omega
        simp only [hpkCap_nz, ↓reduceIte]
        have hpack_hd :
            (ptsToU64 curPtr dqRs (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (curPtr + 8#64) dqRs pkBuf ∗
              ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) ∗
              ptsTo pkBuf dqRs hd.senderRatchetKey.serialize ∗
              (if dqRs = .full then ptsToUninit (pkBuf + BitVec.ofNat 64 hd.senderRatchetKey.serialize.length) (pkCap - hd.senderRatchetKey.serialize.length) ∗ block pkBuf pkCap else emp) ∗
              RustVecU8Own block (curPtr + 24#64) dqRs [] ∗
              DefsLayout.VecProtoMessageKeyOwn block (curPtr + 48#64) dqRs (hd.messageKeys.map .ofGenerator) ∗
              DefsLayout.OptProtoChainKeyOwn block (curPtr + 72#64) dqRs (hd.chainKey.map .ofChainKey)) ⊢
            ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) := by
          rw [hunf_hd]; refine pure_sepConj_intro_left hcur104 ?_
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkCap))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pkBuf))
          simp only [hpkCap_nz, ↓reduceIte]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hcur24, hpkLe, hpk63, hpkNz, hpkBnd⟩ Entails.rfl))
          sep_cancel
        ir_sep_rw [hab0_sp2]
        ir_blk protoFindRecvChainIdx_ir_4
        rw [show (curPtr + 16#64) + 0xfffffffffffffff8#64 = curPtr + 8#64 by bv_omega]
        ir_call (publicKeyDeserializeSpec (ab 0 + 40#64) pkBuf dqRs hd.senderRatchetKey.serialize)
        swap; · exact ⟨rfl, rfl, rfl, by omega, by bv_omega, by omega⟩
        rw [publicKey_deserialize_serialize]
        dsimp only [CurvePubKeyResultOwn]
        ir_exists pad7; ir_pure_left ⟨_, hpad7⟩
        ir_steps
        ir_branch hne1; swap; · exfalso; revert hne1; decide
        have hunf_pk : PublicKeyAt (ab 0 + 41#64) .full hd.senderRatchetKey =
            (⌜(ab 0 + 41#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 41#64) .full hd.senderRatchetKey.bytes.toList) := rfl
        have h41 : (ab 0 + 40#64) + 1#64 = ab 0 + 41#64 := by bv_omega
        rw [h41]
        ir_sep_rw [hunf_pk]
        ir_pure_left _
        have hpk_sp : ptsTo (ab 0 + 41#64) .full hd.senderRatchetKey.bytes.toList =
            (ptsTo (ab 0 + 41#64) .full (hd.senderRatchetKey.bytes.toList.take 16) ∗
             ptsTo (ab 0 + 57#64) .full (hd.senderRatchetKey.bytes.toList.drop 16)) := by
          have hl := hd.senderRatchetKey.bytes.toList_length
          have ha := AtomSep.ptsTo_append (addr := ab 0 + 41#64) (dq := .full)
            (bs1 := hd.senderRatchetKey.bytes.toList.take 16) (bs2 := hd.senderRatchetKey.bytes.toList.drop 16)
            (by simp [hl])
          simp only [List.take_append_drop, List.length_take, hl, show min 16 32 = 16 from rfl,
            BitVec.add_assoc, BitVec.reduceAdd] at ha; exact ha
        ir_sep_rw [hpk_sp]
        refine IRReaches.step rfl ?_
        dsimp only [VDec.IR.wpBlock, protoFindRecvChainIdx_ir_2]
        refine VDec.IR.wpOps_step ⟨.full, hd.senderRatchetKey.bytes.toList.take 16,
          hd.senderRatchetKey.bytes.toList.drop 16, _,
          by simp [hd.senderRatchetKey.bytes.toList_length],
          by simp [hd.senderRatchetKey.bytes.toList_length],
          by
            change _ ⊢ ptsTo (ab 0 + 41#64) .full _ ∗ ptsTo ((ab 0 + 41#64) + 16#64) .full _ ∗ _
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm, ?_⟩
        ir_steps
        have hle32 : (ptsTo (ab 0 + 80#64) .full
              (leBytes128 (word128OfBytesLE (hd.senderRatchetKey.bytes.toList.take 16) 0)) ∗
            ptsTo (ab 0 + 80#64 + 16#64) .full
              (leBytes128 (word128OfBytesLE (hd.senderRatchetKey.bytes.toList.drop 16) 0))) =
            ptsTo (ab 0 + 80#64) .full hd.senderRatchetKey.bytes.toList := by
          have hl := hd.senderRatchetKey.bytes.toList_length
          have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := hd.senderRatchetKey.bytes.toList.take 16) (off := 0) (by simp [hl])
          have h2 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := hd.senderRatchetKey.bytes.toList.drop 16) (off := 0) (by simp [hl])
          have hcat : leBytes128 (word128OfBytesLE (hd.senderRatchetKey.bytes.toList.take 16) 0) ++
              leBytes128 (word128OfBytesLE (hd.senderRatchetKey.bytes.toList.drop 16) 0) =
              hd.senderRatchetKey.bytes.toList := by
            rw [h1, h2]
            simp only [List.drop_zero, List.take_take, Nat.min_self,
              List.take_of_length_le (show (hd.senderRatchetKey.bytes.toList.drop 16).length ≤ 16 by simp [hl]),
              List.take_append_drop]
          conv => rhs; rw [← hcat, AtomSep.ptsTo_append (by simp)]
          simp only [AtomSep.Pure.leBytes128_length]
        conv => enter [5]; dsimp only [VDec.IR.envGet, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, VDec.IR.Val.as64]
        rw [show (ab 0 + 41#64) + 16#64 = ab 0 + 57#64 by bv_omega]
        ir_sep_rw [hle32]
        have hpack_pk80 : ptsTo (ab 0 + 80#64) .full hd.senderRatchetKey.bytes.toList ⊢
            PublicKeyAt (ab 0 + 80#64) .full hd.senderRatchetKey :=
          pure_sepConj_intro_left (by bv_omega) Entails.rfl
        ir_sep_apply hpack_pk80
        ir_call (publicKeyEqSpec (ab 0 + 80#64) theirEkPtr .full dqEk hd.senderRatchetKey theirEk) with eqRet
        swap; · exact ⟨rfl, rfl⟩
        ir_pure_left heqRet; subst eqRet
        ir_steps
        have hf_ab192 : (ptsToUninit (ab 0) 40 ∗ ptsToU8 (ab 0 + 40#64) .full 0#8 ∗
            ptsTo (ab 0 + 41#64) .full (hd.senderRatchetKey.bytes.toList.take 16) ∗
            ptsTo (ab 0 + 57#64) .full (hd.senderRatchetKey.bytes.toList.drop 16) ∗
            ptsTo (ab 0 + (40#64 + 33#64)) .full pad7 ∗ PublicKeyAt (ab 0 + 80#64) .full hd.senderRatchetKey ∗
            ptsToUninit (ab 0 + 112#64) 80) ⊢ |==> ptsToUninit (ab 0) 192 := by
          have h1 : ptsToU8 (ab 0 + 40#64) .full 0#8 ⊢ |==> ptsToUninit (ab 0 + 40#64) 1 :=
            ptsTo_to_uninit (p := ab 0 + 40#64) (bs := [0#8]) (n := 1) rfl
          have h2 : ptsTo (ab 0 + 41#64) .full (hd.senderRatchetKey.bytes.toList.take 16) ∗
              ptsTo (ab 0 + 57#64) .full (hd.senderRatchetKey.bytes.toList.drop 16) ⊢
              |==> ptsToUninit (ab 0 + 41#64) 32 := by
            rw [← hpk_sp]; exact ptsTo_to_uninit (p := ab 0 + 41#64) (bs := hd.senderRatchetKey.bytes.toList) (n := 32) hd.senderRatchetKey.bytes.toList_length
          have h3 : ptsTo (ab 0 + (40#64 + 33#64)) .full pad7 ⊢ |==> ptsToUninit (ab 0 + 73#64) 7 := by
            rw [show ab 0 + (40#64 + 33#64) = ab 0 + 73#64 by bv_omega]
            exact ptsTo_to_uninit (p := ab 0 + 73#64) (bs := pad7) (n := 7) hpad7
          have h4 : PublicKeyAt (ab 0 + 80#64) .full hd.senderRatchetKey ⊢ |==> ptsToUninit (ab 0 + 80#64) 32 :=
            AtomSep.pure_sepConj_elim_left fun _ =>
              ptsTo_to_uninit (p := ab 0 + 80#64) (bs := hd.senderRatchetKey.bytes.toList) (n := 32) hd.senderRatchetKey.bytes.toList_length
          have bp := fun {A B C D : SepProp} (ha : A ⊢ |==> C) (hb : B ⊢ |==> D) =>
            Entails.trans (AtomSep.sepConj_mono ha hb) (AtomSep.bupd_sepConj C D)
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ (bp h1 (bp h2 (bp h3 h4)))) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
          rw [hab0_sp2, show (40 : Nat) = 33 + 7 from rfl, ptsToUninit_add (addr := ab 0 + 40#64) (by decide),
              show (33 : Nat) = 1 + 32 from rfl, ptsToUninit_add (addr := ab 0 + 40#64) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        cases hmatch : (hd.senderRatchetKey == theirEk) with
        | true =>
          simp only [↓reduceIte]
          ir_branch hbit; swap; · exfalso; revert hbit; decide
          ir_sep_apply hf_ab192
          ir_sep_apply hpack_hd
          refine IRReaches.conseq (by
            refine Entails.trans (by sep_cancel : _ ⊢
              (ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ∗
                ProtoChainSliceOwn block (curPtr + 104#64) dqRs (tl.map .ofReceiverChain) ∗ Frame) ∗ _)
              (sepConj_mono_left _ (Entails.trans (by simp only [List.map_cons, ProtoChainSliceOwn]; sep_cancel) hframe)))
            (hret_post 1#64 (BitVec.ofNat 64 idx) (some idx) ⟨rfl, rfl⟩
              (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          ir_branch hbit; · exfalso; revert hbit; decide
          ir_sep_apply hf_ab192
          ir_sep_apply hpack_hd
          ir_blk protoFindRecvChainIdx_ir_3
          cases tl with
          | nil =>
            simp only [List.length_cons, List.length_nil]
            ir_branch heq0; swap; · exfalso; revert heq0; decide
            ir_blk protoFindRecvChainIdx_ir_7
            refine IRReaches.conseq (by
              refine Entails.trans (by sep_cancel : _ ⊢
                (ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ∗
                  ProtoChainSliceOwn block (curPtr + 104#64) dqRs ([].map .ofReceiverChain) ∗ Frame) ∗ _)
                (sepConj_mono_left _ (Entails.trans (by simp only [List.map_cons, ProtoChainSliceOwn]; sep_cancel) hframe)))
              (hret_post 0#64 _ none rfl (by rw [← hfind_eq]; simp [findIdxFrom, hmatch]))
          | cons hd2 tl2 =>
            ir_branch heq0
            · exfalso
              have hne104 : BitVec.ofNat 64 (104 * (hd :: hd2 :: tl2).length) ≠ 104#64 := by
                intro h0; have ht := congrArg BitVec.toNat h0
                have hlt : 104 * (hd :: hd2 :: tl2).length < 2 ^ 64 := by simp at h104_r ⊢; omega
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (104#64 : BitVec 64).toNat = 104 from rfl] at ht
                simp at ht
              exact hne104 (by simpa [AtomSep.subPState] using heq0)
            have hsub104 : BitVec.ofNat 64 (104 * (hd :: hd2 :: tl2).length) - 104#64 =
                BitVec.ofNat 64 (104 * (hd2 :: tl2).length) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by bv_omega
            have hptr104 : (curPtr + 16#64) + 104#64 = (curPtr + 104#64) + 16#64 := by bv_omega
            rw [hsub104, hadd1, hptr104]
            refine IRReaches.conseq ?_
              (ih (idx + 1) (curPtr + 104#64) _ _ _ _ (ProtoChainOwn block curPtr dqRs (.ofReceiverChain hd) ∗ Frame)
                (by simp) (by simp at h104_r ⊢; omega) (by simp at hcur_r ⊢; bv_omega)
                (by rw [← hfind_eq]; simp [findIdxFrom, hmatch])
                (Entails.trans (by simp only [List.map_cons, ProtoChainSliceOwn]; sep_cancel) hframe))
            sep_cancel
    refine IRReaches.conseq ?_
      (hloop (rc :: rest) 0 bufPtr _ _ _ _ emp (by simp) (by simpa using h104) hcurBnd
        (findIdxFrom_zero _ _) (by sep_cancel))
    dsimp only [roCtxBs]; sep_cancel

/-- `RatchetState::find_receiver_chain_index` (`P113`) closed against `CoreCurve` (`0-sorry`). -/
theorem find_receiver_chain_index_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk) :=
  find_receiver_chain_index_of_curve block bufPtr theirEkPtr dqRs dqEk rcs theirEk
    hpl hfind hro
    (fun ptrA ptrB dqA dqB pkA pkB =>
      public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl hcore hbb)
    (fun sretPtr slicePtr dqSlice bs =>
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)

end LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
