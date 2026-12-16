/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.SessionClone0
import ProofLib.VDec.IR.Tactics

/-!
# Shared VDec Mutant Proof Helpers (`VDecMutCommon`)

Shared ABI argument-unpacking lemmas (`IRFnOk` / `IRFnOkWith`), separation-logic
layout open/pack lemmas for `ir_open_inv`, and common bitvector/byte-split
identities used across the standalone Tier 1a VDec mutant proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

open Arm64
open AtomSep (
  AbiSpec Dfrac Entails MachineRegs SepProp emp ptsTo ptsToU128 ptsToU32
  ptsToU64 ptsToUninit ptsToUninit_add ptsTo_append ptsTo_uninit_of_full
  pure_sepConj_intro_left sepConj_mono sepExists sepExists_intro
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt OptProtoChainKeyOwn OptSenderChainAt ProtoChainData
  ProtoChainKeyData ProtoChainOwn ProtoChainSliceOwn ProtoMessageKeyData
  ProtoMessageKeyOwn ProtoMessageKeySliceOwn RatchetStateOwn RustVecU8Own
  VecProtoChainOwn VecProtoMessageKeyOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pack_rustVecU8Src)
open VDec.IR (AllocaId CalleeEnv IRFn IRFnOk IRFnOkWith IRReaches Val allocasUninit)
open VDec.Lift (
  abiCallPost abiCallPostSret abiCallSpec abiCallSpecSret packArgsAux
  packArgsSret
)

/-! ## 1. `IRFnOk` / `IRFnOkWith` ABI Argument-Unpacking Bridges -/

private theorem packArgsAux_cons_inv {r : MachineRegs} {i n : Nat}
    {args : List Val} {rb : MachineRegs}
    (h : packArgsAux r i (n + 1) args = some rb) :
    ∃ (v : BitVec 64) (rest : List Val),
      args = .i64 v :: rest ∧
      packArgsAux (r.writeReg64 (.gpr (BitVec.ofNat 5 i)) v) (i + 1) n rest = some rb := by
  rcases args with _ | ⟨v0, rest⟩
  · simp [packArgsAux] at h
  · cases v0 <;> simp only [packArgsAux] at h
    · cases h
    · exact ⟨_, rest, rfl, h⟩
    · cases h
    · cases h

private theorem packArgsAux_zero_inv {r : MachineRegs} {i : Nat}
    {args : List Val} {rb : MachineRegs}
    (h : packArgsAux r i 0 args = some rb) : args = [] ∧ rb = r := by
  rcases args with _ | _
  · simp [packArgsAux] at h; exact ⟨rfl, h.symm⟩
  · simp [packArgsAux] at h

abbrev abiTailPost (fn : IRFn) (ab : AllocaId → BitVec 64)
    (p : List Val → SepProp) : List Val → SepProp :=
  match fn.allocas with | [] => fun rv => p rv ∗ allocasUninit ab [] 0 | _ => p

private theorem irFnOkWith_of_pack {inv : (AllocaId → BitVec 64) → Prop}
    {fn : IRFn} {callees : CalleeEnv} {s : AbiSpec} {n m : Nat}
    (h : ∀ ab args rb, inv ab → packArgsAux {} 0 n args = some rb →
      IRReaches fn callees ab
        (fun rv => abiCallPost s args m rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry args (s.pre rb ∗ allocasUninit ab fn.allocas 0)
        (tailPost := abiTailPost fn ab (abiCallPost s args m))) :
    IRFnOkWith inv fn callees (abiCallSpec n m s) := fun ab args hinv => by
  cases hpack : packArgsAux {} 0 n args with
  | none =>
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpack]
    exact IRReaches.pure_left False.elim
  | some rb =>
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpack]
    exact h ab args rb hinv hpack

private theorem irFnOkWith_of_packSret {inv : (AllocaId → BitVec 64) → Prop}
    {fn : IRFn} {callees : CalleeEnv} {s : AbiSpec} {n m : Nat}
    (h : ∀ ab args rb, inv ab → packArgsSret n args = some rb →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret s args m rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry args (s.pre rb ∗ allocasUninit ab fn.allocas 0)
        (tailPost := abiTailPost fn ab (abiCallPostSret s args m))) :
    IRFnOkWith inv fn callees (abiCallSpecSret n m s) := fun ab args hinv => by
  cases hpack : packArgsSret n args with
  | none =>
    dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret]; rw [hpack]
    exact IRReaches.pure_left False.elim
  | some rb =>
    dsimp only [abiCallSpecSret, VDec.Lift.abiCallPreSret]; rw [hpack]
    exact h ab args rb hinv hpack

private theorem packArgsSret_cons_inv {n : Nat} {args : List Val}
    {rb : MachineRegs} (h : packArgsSret n args = some rb) :
    ∃ (sret : BitVec 64) (rest : List Val),
      args = .i64 sret :: rest ∧
      packArgsAux ({ x8 := sret }) 0 n rest = some rb := by
  rcases args with _ | ⟨v8, rest⟩
  · simp [packArgsSret] at h
  · cases v8 <;> simp only [packArgsSret] at h
    · cases h
    · exact ⟨_, rest, rfl, h⟩
    · cases h
    · cases h

theorem irFnOkWith_abi2_1 {inv : (AllocaId → BitVec 64) → Prop} {fn : IRFn}
    {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab a0 a1, inv ab →
      IRReaches fn callees ab
        (fun rv => abiCallPost s [.i64 a0, .i64 a1] 1 rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry [.i64 a0, .i64 a1]
        (s.pre { x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
        (tailPost := abiTailPost fn ab (abiCallPost s [.i64 a0, .i64 a1] 1))) :
    IRFnOkWith inv fn callees (abiCallSpec 2 1 s) :=
  irFnOkWith_of_pack fun ab _ _ hinv hp => by
    repeat (replace hp := packArgsAux_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩)
    rcases packArgsAux_zero_inv hp with ⟨rfl, rfl⟩
    exact h ab _ _ hinv

theorem irFnOk_abi2_1 {fn : IRFn} {callees : CalleeEnv} {s : AbiSpec}
    (hallocas : fn.allocas = [])
    (h : ∀ ab a0 a1,
      IRReaches fn callees ab
        (fun rv => abiCallPost s [.i64 a0, .i64 a1] 1 rv ∗ emp)
        fn.entry [.i64 a0, .i64 a1] (s.pre { x0 := a0, x1 := a1 } ∗ emp)
        (tailPost := fun rv => abiCallPost s [.i64 a0, .i64 a1] 1 rv ∗ emp)) :
    IRFnOk fn callees (abiCallSpec 2 1 s) := fun ab args =>
  irFnOkWith_abi2_1 (inv := fun _ => True) (fun ab a0 a1 _ => by
    dsimp only [abiTailPost]
    rw [show allocasUninit ab fn.allocas 0 = emp by rw [hallocas]; rfl, hallocas]
    exact h ab a0 a1) ab args trivial

theorem irFnOkWith_abi7_1 {inv : (AllocaId → BitVec 64) → Prop} {fn : IRFn}
    {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab a0 a1 a2 a3 a4 a5 a6, inv ab →
      IRReaches fn callees ab
        (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4,
          .i64 a5, .i64 a6] 1 rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
        (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5,
                 x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
        (tailPost := abiTailPost fn ab (abiCallPost s [.i64 a0, .i64 a1, .i64 a2,
          .i64 a3, .i64 a4, .i64 a5, .i64 a6] 1))) :
    IRFnOkWith inv fn callees (abiCallSpec 7 1 s) :=
  irFnOkWith_of_pack fun ab _ _ hinv hp => by
    repeat (replace hp := packArgsAux_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩)
    rcases packArgsAux_zero_inv hp with ⟨rfl, rfl⟩
    exact h ab _ _ _ _ _ _ _ hinv

theorem irFnOkWith_abiSret1 {inv : (AllocaId → BitVec 64) → Prop} {fn : IRFn}
    {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab sret a0, inv ab →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret s [.i64 sret, .i64 a0] 0 rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0]
        (s.pre { x8 := sret, x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
        (tailPost := abiTailPost fn ab (abiCallPostSret s [.i64 sret, .i64 a0] 0))) :
    IRFnOkWith inv fn callees (abiCallSpecSret 1 0 s) :=
  irFnOkWith_of_packSret fun ab _ _ hinv hp => by
    replace hp := packArgsSret_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩
    repeat (replace hp := packArgsAux_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩)
    rcases packArgsAux_zero_inv hp with ⟨rfl, rfl⟩
    exact h ab _ _ hinv

theorem irFnOkWith_abiSret3 {inv : (AllocaId → BitVec 64) → Prop} {fn : IRFn}
    {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab sret a0 a1 a2, inv ab →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] 0 rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2]
        (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗
          allocasUninit ab fn.allocas 0)
        (tailPost := abiTailPost fn ab
          (abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] 0))) :
    IRFnOkWith inv fn callees (abiCallSpecSret 3 0 s) :=
  irFnOkWith_of_packSret fun ab _ _ hinv hp => by
    replace hp := packArgsSret_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩
    repeat (replace hp := packArgsAux_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩)
    rcases packArgsAux_zero_inv hp with ⟨rfl, rfl⟩
    exact h ab _ _ _ _ hinv

theorem irFnOkWith_abiSret7 {inv : (AllocaId → BitVec 64) → Prop} {fn : IRFn}
    {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6, inv ab →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2,
          .i64 a3, .i64 a4, .i64 a5, .i64 a6] 0 rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4,
          .i64 a5, .i64 a6]
        (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4,
                 x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
        (tailPost := abiTailPost fn ab (abiCallPostSret s [.i64 sret, .i64 a0,
          .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] 0))) :
    IRFnOkWith inv fn callees (abiCallSpecSret 7 0 s) :=
  irFnOkWith_of_packSret fun ab _ _ hinv hp => by
    replace hp := packArgsSret_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩
    repeat (replace hp := packArgsAux_cons_inv hp; rcases hp with ⟨_, _, rfl, hp⟩)
    rcases packArgsAux_zero_inv hp with ⟨rfl, rfl⟩
    exact h ab _ _ _ _ _ _ _ _ hinv

/-! ## 2. Layout Open/Pack Helpers for `ir_open_inv` and `sep_rw` -/

/-- Unpacked spatial body of `RustVecU8Own` for a fixed `(cap, buf)`. -/
abbrev RustVecU8Body (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (buf : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
  ptsToU64 (ptr + 8#64) dq buf ∗
  ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp else
    ptsTo buf dq bs ∗
    (if dq = .full then
      ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block buf cap
     else emp))

theorem rustVecU8Own_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr dq bs =
      (∃ₛ cap buf,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        RustVecU8Body block ptr dq cap buf bs) := rfl

theorem rustVecU8Own_full_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block ptr .full bs =
      (∃ₛ cap buf,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full buf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else
          ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block buf cap)) := by
  unfold RustVecU8Own; simp only [↓reduceIte]

theorem protoMessageKeyOwn_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) :
    ProtoMessageKeyOwn block ptr dq mk =
      (∃ₛ pad : List (BitVec 8),
        ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block ptr dq mk.cipherKey ∗
        RustVecU8Own block (ptr + 24#64) dq mk.macKey ∗
        RustVecU8Own block (ptr + 48#64) dq mk.iv ∗
        RustVecU8Own block (ptr + 72#64) dq mk.seed ∗
        ptsToU32 (ptr + 96#64) dq mk.index ∗
        ptsTo (ptr + 100#64) dq pad) := rfl

theorem protoChainOwn_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) :
    ProtoChainOwn block ptr dq ch =
      (⌜ptr.toNat + 104 ≤ 2 ^ 64⌝ ∗
        RustVecU8Own block ptr dq ch.senderRatchetKey ∗
        RustVecU8Own block (ptr + 24#64) dq ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (ptr + 48#64) dq ch.messageKeys ∗
        OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey) := rfl

theorem vecProtoMessageKeyOwn_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyOwn block ptr dq mks =
      (∃ₛ cap buf,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ mks.length ≤ cap ∧ cap < 2 ^ 63 ∧
          104 * cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧
          buf.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) dq buf ∗
        ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 mks.length) ∗
        (if cap = 0 then emp else
          ProtoMessageKeySliceOwn block buf dq mks ∗
          (if dq = .full then
            ptsToUninit (buf + BitVec.ofNat 64 (104 * mks.length))
              (104 * (cap - mks.length)) ∗ block buf (104 * cap)
           else emp))) := rfl

theorem vecProtoChainOwn_full_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (chs : List ProtoChainData) :
    VecProtoChainOwn block ptr .full chs =
      (∃ₛ cap buf,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ chs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          104 * cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat % 8 = 0 ∧
          buf.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full buf ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        (if cap = 0 then emp else
          ProtoChainSliceOwn block buf .full chs ∗
          ptsToUninit (buf + BitVec.ofNat 64 (104 * chs.length))
            (104 * (cap - chs.length)) ∗ block buf (104 * cap))) := by
  unfold VecProtoChainOwn; simp only [↓reduceIte]

theorem optProtoChainKeyOwn_none_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) :
    OptProtoChainKeyOwn block ptr dq none =
      (∃ₛ tail : List (BitVec 8),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
        ptsToU64 ptr dq vecNoneNicheWord ∗
        ptsTo (ptr + 8#64) dq tail) := rfl

theorem optProtoChainKeyOwn_some_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ck : ProtoChainKeyData) :
    OptProtoChainKeyOwn block ptr dq (some ck) =
      (∃ₛ pad : List (BitVec 8),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block ptr dq ck.key ∗
        ptsToU32 (ptr + 24#64) dq ck.index ∗
        ptsTo (ptr + 28#64) dq pad) := rfl

theorem chainKeyAt_open (ptr : BitVec 64) (dq : Dfrac)
    (ck : CryptoGames.LibsignalSession.ChainKey) :
    ChainKeyAt ptr dq ck =
      (⌜ptr.toNat + 36 ≤ 2 ^ 64⌝ ∗
        ptsTo ptr dq (CryptoGames.HMAC.keyToBytes32 ck.key) ∗
        ptsToU32 (ptr + 32#64) dq ck.index) := rfl

theorem ratchetStateOwn_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac)
    (rs : CryptoGames.LibsignalSession.RatchetState) :
    RatchetStateOwn block ptr dq rs =
      (∃ₛ rsPad : List (BitVec 8),
        ⌜ptr.toNat + 176 ≤ 2 ^ 64 ∧ rsPad.length = 4⌝ ∗
        VecProtoChainOwn block ptr dq
          (rs.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (ptr + 0x18#64) dq rs.senderChain ∗
        ptsTo (ptr + 0x80#64) dq (CryptoGames.HMAC.keyToBytes32 rs.rootKey) ∗
        ptsToU64 (ptr + 0xa0#64) dq (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (ptr + 0xa8#64) dq rs.previousCounter ∗
        ptsTo (ptr + 0xac#64) dq rsPad) := rfl

theorem pack_rustVecU8_tight (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n)
    (hn : 0 < n) (hn63 : n < 2 ^ 63) (hne : bufPtr ≠ 0#64)
    (hbd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr n) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [hlen]
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hn63, hne, hbd⟩ ?_
  simp only [show n ≠ 0 by omega, ↓reduceIte, Nat.sub_self,
    AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj]; sep_perm

theorem pack_rustVecU8_tight32 (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 32#64 ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 32#64 ∗
      ptsTo bufPtr .full bs ∗ block bufPtr 32) ⊢
    RustVecU8Own block hdrPtr .full bs :=
  pack_rustVecU8_tight block hdrPtr bufPtr bs 32 hhdr hlen (by decide) (by decide) hne hbd

theorem pack_optProtoChainKey_none (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (tail : List (BitVec 8))
    (hbd : ptr.toNat + 32 ≤ 2 ^ 64) (hlen : tail.length = 24) :
    (ptsToU64 ptr dq vecNoneNicheWord ∗ ptsTo (ptr + 8#64) dq tail) ⊢
      OptProtoChainKeyOwn block ptr dq none := by
  unfold OptProtoChainKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left ⟨hbd, hlen⟩ Entails.rfl

theorem pack_optProtoChainKey_some (block : BitVec 64 → Nat → SepProp)
    (ptr buf : BitVec 64) (dq : Dfrac) (cap : Nat) (ck : ProtoChainKeyData)
    (pad : List (BitVec 8))
    (hbd : ptr.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4)
    (hv : ptr.toNat + 24 ≤ 2 ^ 64 ∧ ck.key.length ≤ cap ∧ cap < 2 ^ 63 ∧
      buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64) :
    (RustVecU8Body block ptr dq cap buf ck.key ∗
      ptsToU32 (ptr + 24#64) dq ck.index ∗ ptsTo (ptr + 28#64) dq pad) ⊢
    OptProtoChainKeyOwn block ptr dq (some ck) := by
  unfold OptProtoChainKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hbd, hpad⟩ ?_
  have h := pack_rustVecU8Src (block := block) (ptr := ptr) (bufPtr := buf)
    (dq := dq) (cap := cap) (bs := ck.key) hv
  dsimp only [RustVecU8Body]
  sep_rw [h]; sep_perm

theorem demote_chainKeyAt (p : BitVec 64)
    (ck : CryptoGames.LibsignalSession.ChainKey) :
    (ptsTo p .full (CryptoGames.HMAC.keyToBytes32 ck.key) ∗
      ptsToU32 (p + 32#64) .full ck.index) ⊢ |==> ptsToUninit p 36 := by
  have h32 : (CryptoGames.HMAC.keyToBytes32 ck.key).length = 32 := by
    simp [CryptoGames.HMAC.keyToBytes32]
  have h1 : ptsTo p .full (CryptoGames.HMAC.keyToBytes32 ck.key) ⊢
      |==> ptsToUninit p 32 := by
    rw [← h32]; exact ptsTo_uninit_of_full _ _
  have h2 : ptsToU32 (p + 32#64) .full ck.index ⊢
      |==> ptsToUninit (p + 32#64) 4 := ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
  rw [← ptsToUninit_add (by decide)]; exact Entails.rfl

/-! ## 3. Common Byte/BitVec Identities -/

theorem ptsTo_split_at (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le hk]

theorem ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h32 : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.take_of_length_le (by simp [h32])]
  have h3 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16)
    (bs2 := bs.drop 16) (by simp [h32])
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at h3
  rw [h1, h2, ← h3]

theorem ptsTo_merge32_pairQ (p : BitVec 64) (bs : List (BitVec 8))
    (h32 : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (bs.drop 16) 0))) =
    ptsTo p .full bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [h32]),
    List.drop_zero, List.drop_zero, List.take_take, Nat.min_self,
    List.take_of_length_le (by simp [h32] : (bs.drop 16).length ≤ 16)]
  conv_rhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h32]), show (bs.take 16).length = 16 by simp [h32]]

theorem subPState_c_lt_ofNat64 {i n : Nat} (hlt : i < n) (hn : n < 2 ^ 64) :
    (AtomSep.subPState (BitVec.ofNat 64 i) (BitVec.ofNat 64 n)).c = false := by
  rw [VDec.IR.subPState_c_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
  simp [show ¬(n ≤ i) by omega]

theorem ofNat64_beq_zero_false {n : Nat} (h0 : n ≠ 0) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  exact h0 ht

end BugInjection.Proofs.Computational.Tier1a.VDecMutCommon
