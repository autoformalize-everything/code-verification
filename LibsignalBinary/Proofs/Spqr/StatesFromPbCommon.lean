/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase

/-!
# SPQR v1.6.0 `States::from_pb` Shared Resource Budgets & Error Packing (`StatesFromPbCommon`)

Shared resource budgets (`statesFromPbPhysNeed`, `statesFromPbSlotsNeed`, `statesFromPbStackNeed`),
`0x980`-byte stack frame invariants (`CsStatesFrame`), error-witness packing (`SpqrErrWitness`),
and nested `Vec<Vec<u8>>` drop-loop arithmetic for `States::from_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps inlineAuthPhysCost inlineAuthSlotsCost
  leBytes64_length ptsTo_leBytes64_pair
)

/-! ## 1. `States::from_pb` Resource Budgets (`PhysNeed`, `SlotsNeed`, `StackNeed`) -/

@[expose] def optInlineAuthPhys : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => inlineAuthPhysCost a

@[expose] def optInlineAuthSlots : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => inlineAuthSlotsCost a

@[expose] def optCallAuthPhys {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => deps.authPhysNeed a

@[expose] def optCallAuthSlots {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option ProtoAuthenticator → Nat
  | none => 0
  | some a => deps.authSlotsNeed a

@[expose] def optEncPhys {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialEncoder → Nat
  | none => 0
  | some epb => deps.encPhysNeed (pbToProtoPolyEncoder epb)

@[expose] def optEncSlots {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialEncoder → Nat
  | none => 0
  | some epb => deps.encSlotsNeed (pbToProtoPolyEncoder epb)

@[expose] def optDecPhys {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialDecoder → Nat
  | none => 0
  | some dpb => deps.decPhysNeed (pbToProtoPolyDecoder dpb)

@[expose] def optDecSlots {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Option PolynomialDecoder → Nat
  | none => 0
  | some dpb => deps.decSlotsNeed (pbToProtoPolyDecoder dpb)

/-- Total heap physical-byte budget required by `States::from_pb` on `pb`. -/
@[expose] def statesFromPbPhysNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State) : Nat :=
  match pb.innerState with
  | none => 0
  | some (.keysUnsampled v) =>
    match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth
  | some (.keysSampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingHdr
  | some (.headerSent v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingEk + optDecPhys deps v.receivingCt1
  | some (.ct1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optEncPhys deps v.sendingEk
  | some (.ekSentCt1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optDecPhys deps v.receivingCt2
  | some (.noHeaderReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optDecPhys deps v.receivingHdr
  | some (.headerReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optDecPhys deps v.receivingEk
  | some (.ct1Sampled v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optEncPhys deps v.sendingCt1 + optDecPhys deps v.receivingEk
  | some (.ekReceivedCt1Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingCt1
  | some (.ct1Acknowledged v) =>
    (match v.uc with | none => 0 | some u => optCallAuthPhys deps u.auth) +
      optDecPhys deps v.receivingEk
  | some (.ct2Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthPhys u.auth) +
      optEncPhys deps v.sendingCt2

/-- Total `mmap` slot budget required by `States::from_pb` on `pb`. -/
@[expose] def statesFromPbSlotsNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State) : Nat :=
  match pb.innerState with
  | none => 0
  | some (.keysUnsampled v) =>
    match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth
  | some (.keysSampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingHdr
  | some (.headerSent v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingEk + optDecSlots deps v.receivingCt1
  | some (.ct1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optEncSlots deps v.sendingEk
  | some (.ekSentCt1Received v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optDecSlots deps v.receivingCt2
  | some (.noHeaderReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optDecSlots deps v.receivingHdr
  | some (.headerReceived v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optDecSlots deps v.receivingEk
  | some (.ct1Sampled v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optEncSlots deps v.sendingCt1 + optDecSlots deps v.receivingEk
  | some (.ekReceivedCt1Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingCt1
  | some (.ct1Acknowledged v) =>
    (match v.uc with | none => 0 | some u => optCallAuthSlots deps u.auth) +
      optDecSlots deps v.receivingEk
  | some (.ct2Sampled v) =>
    (match v.uc with | none => 0 | some u => optInlineAuthSlots u.auth) +
      optEncSlots deps v.sendingCt2

/-- Callee stack headroom required below `sp0 = rb0.sp - 0x980#64` inside `States::from_pb`. -/
@[expose] def statesSubStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  max
    (max
      (max (max deps.allocSN deps.deallocSN) (max deps.encStackNeed deps.decStackNeed))
      (max
        (0xb0 + max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN)
        (0x90 + max deps.authStackNeed deps.deallocSN)))
    (max
      (max deps.dropPoly16SN (max deps.dropPolyEncSN deps.dropProtoEncSN))
      (max deps.dropCt1SentSN (max deps.dropEkSentSN deps.dropPbCt1EkSN)))

@[expose] def statesFromPbStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  0x980 + statesSubStackNeed deps

/-! ## 2. Shared Error Witness & Packing Helpers -/

/-- Pointer-independent witness that `3` 64-bit words `[w0, w1, w2]` form a valid `24`-byte
`SpqrErrorOwn` payload for `err` (carrying the discarded `&'static str` slice when
`err = .invalidParams msg`). -/
@[expose] def SpqrErrWitness (w0 w1 w2 : BitVec 64) (err : Error) : SepProp :=
  let bs := leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)
  ⌜SpqrErrorBytesMatch bs err⌝ ∗
  match err with
  | .invalidParams msg =>
    ∃ₛ sPtr : BitVec 64,
      let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
      ⌜bs.extract 8 16 = leBytes64 sPtr ∧
        bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr .discarded msgBytes
  | _ => emp

theorem spqrErrWitness_of_tag_stateDecode (w0 w1 w2 : BitVec 64) (h0 : w0.truncate 8 = 0#8) :
    emp ⊢ SpqrErrWitness w0 w1 w2 .stateDecode := by
  dsimp only [SpqrErrWitness]
  have hhead : (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2))[0]? = some 0#8 := by
    rw [← h0]; rfl
  have hbm : SpqrErrorBytesMatch (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) .stateDecode :=
    ⟨by simp, hhead, trivial⟩
  exact pure_sepConj_intro_left hbm Entails.rfl

theorem spqrErrWitness_stateDecode (w1 w2 : BitVec 64) :
    emp ⊢ SpqrErrWitness 0#64 w1 w2 .stateDecode :=
  spqrErrWitness_of_tag_stateDecode 0#64 w1 w2 rfl

theorem spqrErrWitness_of_tag_msgDecode (w0 w1 w2 : BitVec 64) (h0 : w0.truncate 8 = 2#8) :
    emp ⊢ SpqrErrWitness w0 w1 w2 .msgDecode := by
  dsimp only [SpqrErrWitness]
  have hhead : (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2))[0]? = some 2#8 := by
    rw [← h0]; rfl
  have hbm : SpqrErrorBytesMatch (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) .msgDecode :=
    ⟨by simp, hhead, trivial⟩
  exact pure_sepConj_intro_left hbm Entails.rfl

theorem spqrErrWitness_msgDecode (w1 w2 : BitVec 64) :
    emp ⊢ SpqrErrWitness 2#64 w1 w2 .msgDecode :=
  spqrErrWitness_of_tag_msgDecode 2#64 w1 w2 rfl

private theorem leBytes64_word64_exact8 {s : List (BitVec 8)} (h : s.length = 8) :
    leBytes64 (word64OfBytesLE s 0) = s := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq h)]

/-- Unpack any `SpqrErrorOwn srcPtr .full err` (`24` B) into `3` `ptsToU64` words plus
`SpqrErrWitness w0 w1 w2 err`. -/
theorem unpack_spqrErr_3u64 (srcPtr : BitVec 64) (err : Error) :
    SpqrErrorOwn srcPtr .full err ⊢
      ∃ₛ w0 w1 w2 : BitVec 64,
        ptsToU64 srcPtr .full w0 ∗
        ptsToU64 (srcPtr + 8#64) .full w1 ∗
        ptsToU64 (srcPtr + 16#64) .full w2 ∗
        SpqrErrWitness w0 w1 w2 err := by
  unfold SpqrErrorOwn
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨_, hbm⟩ => ?_
  have hbs24 : bs.length = 24 := hbm.1
  have hs0 : (bs.take 8).length = 8 := by simp [List.length_take, hbs24]
  have hs1 : ((bs.drop 8).take 8).length = 8 := by simp [List.length_take, List.length_drop, hbs24]
  have hs2 : (bs.drop 16).length = 8 := by simp [List.length_drop, hbs24]
  let w0 := word64OfBytesLE (bs.take 8) 0
  let w1 := word64OfBytesLE ((bs.drop 8).take 8) 0
  let w2 := word64OfBytesLE (bs.drop 16) 0
  have hw0 : leBytes64 w0 = bs.take 8 := leBytes64_word64_exact8 hs0
  have hw1 : leBytes64 w1 = (bs.drop 8).take 8 := leBytes64_word64_exact8 hs1
  have hw2 : leBytes64 w2 = bs.drop 16 := leBytes64_word64_exact8 hs2
  have hbs_eq : bs = leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) := by
    rw [hw0, hw1, hw2]
    have h16 : bs.drop 16 = (bs.drop 8).drop 8 := by simp [List.drop_drop]
    rw [h16, List.take_append_drop, List.take_append_drop]
  have hm0 : ptsTo srcPtr .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) =
      (ptsToU64 srcPtr .full w0 ∗
        ptsToU64 (srcPtr + 8#64) .full w1 ∗
        ptsToU64 (srcPtr + 16#64) .full w2) := by
    rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
      show (srcPtr + 8#64) + 8#64 = srcPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
    rfl
  rw [hbs_eq] at hbm ⊢
  rw [hm0]
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ w1)
  refine Entails.trans ?_ (sepExists_intro _ w2)
  dsimp only [SpqrErrWitness]
  simp only [sepConj_assoc]
  exact sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hbm Entails.rfl)))

/-- Repack `3` 64-bit words `[w0, w1, w2]` at `errPtr` (`24` B) + `SpqrErrWitness w0 w1 w2 err`
into `SpqrErrorOwn errPtr .full err`. -/
theorem pack_spqrErr_3u64 (errPtr w0 w1 w2 : BitVec 64) (err : Error)
    (hbnd : errPtr.toNat + 0x18 ≤ 2 ^ 64) :
    (ptsToU64 errPtr .full w0 ∗ ptsToU64 (errPtr + 8#64) .full w1 ∗
      ptsToU64 (errPtr + 16#64) .full w2 ∗ SpqrErrWitness w0 w1 w2 err) ⊢
      SpqrErrorOwn errPtr .full err := by
  dsimp only [SpqrErrWitness]
  have hm1 : (ptsToU64 (errPtr + 8#64) .full w1 ∗ ptsToU64 (errPtr + 16#64) .full w2) =
      ptsTo (errPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    rw [ptsTo_leBytes64_pair, show (errPtr + 8#64) + 8#64 = errPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
  have hm0 : ptsTo errPtr .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) =
      (ptsToU64 errPtr .full w0 ∗ ptsTo (errPtr + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) := by
    rw [ptsTo_append (by simp), leBytes64_length]; rfl
  refine Entails.trans (show _ ⊢
      (⌜SpqrErrorBytesMatch (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) err⌝ ∗
        ptsToU64 errPtr .full w0 ∗
        (ptsToU64 (errPtr + 8#64) .full w1 ∗ ptsToU64 (errPtr + 16#64) .full w2) ∗ _) by
        sep_frame; exact Entails.rfl) ?_
  refine pure_sepConj_elim_left fun hbm => ?_
  rw [hm1, ← sepConj_assoc, ← hm0]
  unfold SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)))
  exact pure_sepConj_intro_left ⟨hbnd, hbm⟩ Entails.rfl

end LibsignalBinary.Proofs.Spqr.StatesFromPbCommon
