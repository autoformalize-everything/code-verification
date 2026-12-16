/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.High.Fuse
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 `Chain` & `V1State` Outer (`ProtoEncodeStateVDecChain`)

Verifies `B58..B86` of `pqEncIR` (`ProofLib.VDec.V2`):
- `b84_v1_ok`: `Option<PqRatchetState::Inner>` outer header + dispatch to `B88` (`b88_v1_switch_ok`) / `B87`,
- `b69_epoch_loop_ok`: repeated `ChainEpochPB` loop (`B68..B73`),
- `b58_chain_ok`: `Option<ChainPB>` encoding (`B58..B83`),
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecChain

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  addPState subPState ptsTo_append sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeInt32Field encodeUint64Field encodeBytesField
  encodeMessage encodeOptMessage encodeRepeatedMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn
  ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecJtAtom SpqrByteVecCapOwn encodeMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (encodeMessage_len_ge_two)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  PqEncWP PqEncDeps pq_conseq
  pq_call_encLen pq_call_varint pq_call_msgDyn1 pq_call_chainParams
  pack_ex_pure encodeVarint_length_eq encodeKey_2_lenDelim encodeKey_3_lenDelim
  encodeInt32Field_zero encodeUint64Field_zero encodeBytesField_zero
  wp_pull_ex wp_peek_opt_niche1 wp_peek_vec_head V1Word0Spec
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C (b88_v1_switch_ok)
open VDec.IR (Val)
open VDec.High (fuse_sub_EQ)

/-! ## 1. Local Bitvector, `ChainPBOwn` Pack & V2 Peek Helpers -/

theorem ptsToU32_pair_eq_u64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 32) :
    (ptsToU32 addr dq lo ∗ ptsToU32 (addr + 4#64) dq hi) = ptsToU64 addr dq (hi ++ lo) := by
  change (ptsTo addr dq (leBytes32 lo) ∗ ptsTo (addr + 4#64) dq (leBytes32 hi)) =
    ptsTo addr dq (leBytes64 (hi ++ lo))
  have h1 : (hi ++ lo).extractLsb' 0 32 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_extractLsb', hi32, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have h2 : (hi ++ lo).extractLsb' 32 32 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_extractLsb', hi32, decide_true, Bool.true_and, BitVec.getLsbD_append]
    have hge : ¬ (32 + i < 32) := by omega
    simp [hge]
  rw [AtomSep.leBytes64_eq_append32 (hi ++ lo), h1, h2]
  have hl1 : (leBytes32 lo).length = 4 := rfl
  have hl2 : (leBytes32 hi).length = 4 := rfl
  exact (ptsTo_append (by omega : (leBytes32 lo).length + (leBytes32 hi).length ≤ 2 ^ 64)).symm

theorem append32_trunc32 (hi lo : BitVec 32) : (hi ++ lo).truncate 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_setWidth, hi32, decide_true, Bool.true_and, BitVec.getLsbD_append, ↓reduceIte]

theorem append32_lsr32_trunc32 (hi lo : BitVec 32) :
    ((hi ++ lo) >>> (32 % 64)).truncate 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_setWidth, hi32, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append]
  have hge : ¬ (32 % 64 + i < 32) := by omega
  have hsub : 32 % 64 + i - 32 = i := by omega
  simp [hge, hsub]

private theorem bv64_mul_112_shl {n : Nat} (h : n * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 n <<< (7 % 64)) - (BitVec.ofNat 64 n <<< (4 % 64)) =
      BitVec.ofNat 64 (n * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h7 : (BitVec.ofNat 64 n <<< (7 % 64)).toNat = n * 128 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (7 % 64 : Nat) = 7 by decide,
      Nat.shiftLeft_eq, show 2 ^ 7 = 128 by decide, Nat.mod_eq_of_lt (by omega)]
  have h4 : (BitVec.ofNat 64 n <<< (4 % 64)).toNat = n * 16 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (4 % 64 : Nat) = 4 by decide,
      Nat.shiftLeft_eq, show 2 ^ 4 = 16 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h7, h4]; omega), h7, h4, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_sub_112 {k : Nat} (h : (k + 1) * 112 < 2 ^ 63) :
    BitVec.ofNat 64 ((k + 1) * 112) - 0x70#64 = BitVec.ofNat 64 (k * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h112 : (0x70#64 : BitVec 64).toNat = 112 := by decide
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h112, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    h112, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_112_eq_false {k : Nat} (hk : 0 < k) (h : (k + 1) * 112 < 2 ^ 63) :
    ConditionHolds .EQ (subPState (BitVec.ofNat 64 ((k + 1) * 112)) 0x70#64) = false := by
  rw [fuse_sub_EQ, beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  have hlt1 : (k + 1) * 112 < 2 ^ 64 := by omega
  have h112 : (0x70#64 : BitVec 64).toNat = 112 := by decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, h112] at ht; omega

theorem pack_chainPBOwn {block : BitVec 64 → Nat → SepProp} {p lBuf : BitVec 64}
    {dq : Dfrac} {ch : ChainPB} {lCap : Nat}
    (hp : p.toNat + 0x50 ≤ 2 ^ 64 ∧ ch.links.length ≤ lCap ∧ lCap * 112 < 2 ^ 63 ∧
      lBuf ≠ 0#64 ∧ lBuf.toNat % 8 = 0 ∧ lBuf.toNat + lCap * 112 ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 lCap) ∗ ptsToU64 (p + 8#64) dq lBuf ∗
      ptsToU64 (p + 0x10#64) dq (BitVec.ofNat 64 ch.links.length) ∗
      (if lCap = 0 then emp else ChainEpochPBSliceOwn block lBuf dq ch.links ∗
        if dq = .full then
          ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
          block lBuf (lCap * 112) else emp) ∗
      SpqrByteVecOwn block (p + 0x18#64) dq ch.nextRoot ∗
      ptsToU64 (p + 0x30#64) dq ch.currentEpoch ∗ ptsToU64 (p + 0x38#64) dq ch.sendEpoch ∗
      OptChainParamsPBOwn (p + 0x40#64) dq ch.params ∗ ptsToU32 (p + 0x4c#64) dq ch.direction) ⊢
      ChainPBOwn block p dq ch := by
  let body (c : Nat) (b : BitVec 64) : SepProp :=
    ⌜p.toNat + 0x50 ≤ 2 ^ 64 ∧ ch.links.length ≤ c ∧ c * 112 < 2 ^ 63 ∧
      b ≠ 0#64 ∧ b.toNat % 8 = 0 ∧ b.toNat + c * 112 ≤ 2 ^ 64⌝ ∗
    ptsToU64 p dq (BitVec.ofNat 64 c) ∗ ptsToU64 (p + 8#64) dq b ∗
    ptsToU64 (p + 0x10#64) dq (BitVec.ofNat 64 ch.links.length) ∗
    (if c = 0 then emp else ChainEpochPBSliceOwn block b dq ch.links ∗
      if dq = .full then
        ptsToUninit (b + BitVec.ofNat 64 (ch.links.length * 112)) ((c - ch.links.length) * 112) ∗
        block b (c * 112) else emp) ∗
    SpqrByteVecOwn block (p + 0x18#64) dq ch.nextRoot ∗
    ptsToU64 (p + 0x30#64) dq ch.currentEpoch ∗ ptsToU64 (p + 0x38#64) dq ch.sendEpoch ∗
    OptChainParamsPBOwn (p + 0x40#64) dq ch.params ∗ ptsToU32 (p + 0x4c#64) dq ch.direction
  change _ ⊢ ∃ₛ c, ∃ₛ b, body c b
  exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
    (Entails.trans (sepExists_intro (body lCap) lBuf) (sepExists_intro (fun c => ∃ₛ b, body c b) lCap))

private theorem wp_peek_optEpochDir {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB)
    (hperm : P ⊢ OptEpochDirectionPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptEpochDirectionPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptEpochDirectionPBOwn block p dq) 56 rfl
    (fun ed hk' => wp_pull_ex fun pad =>
      wp_peek_vec_head p dq ed.next fun cap r hcap hr =>
        hk' cap r hcap (Entails.trans hr (sepExists_intro (fun x =>
          ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ x.length = 4⌝ ∗ SpqrByteVecOwn block p dq ed.next ∗
          SpqrByteVecOwn block (p + 0x18#64) dq ed.prev ∗
          ptsToU32 (p + 0x30#64) dq ed.ctr ∗ ptsTo (p + 0x34#64) dq x) pad)))
    hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

/-! ## 2. `B84..B86`: `Option<PqRatchetState::Inner>` Outer Header & Dispatch -/

theorem b84_v1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (optInner : Option PqRatchetState.Inner) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hwInner : match optInner with
      | none => wInner = nicheMinus3Word
      | some (.v1 v) => V1Word0Spec v wInner)
    (hfit : curBs.length + (match optInner with
      | none => []
      | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq optInner ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ match optInner with
            | none => []
            | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 84
      [.i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64), .i64 selfPtr]
      (OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq optInner ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
        Frame) tailPost := by
  pq_enter
  cases optInner with
  | none =>
    rw [hwInner, show ConditionHolds .EQ (addPState nicheMinus3Word 3#64) = true by decide]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    rw [List.append_nil] at hk
    refine pq_conseq (by sep_perm : _ ⊢ _ ∗
      ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
      (pq_conseq (sepConj_elim_left _ _) hk)
  | some inner =>
    cases inner with | v1 v =>
    dsimp only at hwInner hfit hk
    dsimp only [OptPqRatchetInnerPBOwn] at hk ⊢
    rw [hwInner.1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    have hge2 := encodeMessage_len_ge_two V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
    have hmlen := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
    open_vec_push bufPtr cap hvf curBs; pq_enter; pq_steps
    close_vec_byte curBs, 0x1a#8, hvf
    pq_call_enc (deps.fnSpec_encLen_18 (selfPtr + 0x80#64) v)
    · pq_steps
      pq_call_var deps, (BitVec.ofNat 64 (V1State.encodedLen v)),
        (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x1a#8])
      · pq_steps
        have henc_v : encodeMessage V1State.encodeRaw 3#32 v =
            [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen v)) ++ V1State.encodeRaw v := by
          unfold encodeMessage; rw [encodeKey_3_lenDelim]; rfl
        cases hv : v with | mk is =>
        cases is with
        | none =>
          rw [hv] at hwInner hk henc_v
          rw [hwInner.2, show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
          refine ⟨Bool.noConfusion, fun _ => ?_⟩
          have hbs : (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨none⟩)) =
              curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨none⟩ := by
            rw [henc_v, show V1State.encodeRaw ⟨none⟩ = [] from rfl, List.append_nil, List.append_assoc]
          rw [hbs]
          refine pq_conseq (by sep_perm : _ ⊢ _ ∗
            ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
            (pq_conseq (sepConj_elim_left _ _) hk)
        | some s =>
          rw [hv] at hwInner hk hfit henc_v hmlen
          have hne2 : ConditionHolds .NE (addPState wInner 2#64) = true := by
            cases s with | ct1Sampled _ => exact hwInner.2.1 | _ => rw [hwInner.2]; decide
          rw [hne2]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          have hfit_s : ((curBs ++ [0x1a#8]) ++
              encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨some s⟩))).length +
              (V1State.InnerState.encode s).length ≤ cap := by
            simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
            change curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.encodeRaw ⟨some s⟩).length) +
              (V1State.encodeRaw ⟨some s⟩).length ≤ cap
            omega
          refine pq_conseq (by sep_perm) (b88_v1_switch_ok deps s hvf hwInner hfit_s ?_)
          have hbs : ((curBs ++ [0x1a#8]) ++
              encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨some s⟩))) ++
              V1State.InnerState.encode s = curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨some s⟩ := by
            rw [henc_v, show V1State.encodeRaw ⟨some s⟩ = V1State.InnerState.encode s from rfl]
            simp only [List.append_assoc]
          rw [hbs]; exact pq_conseq (by sep_perm) hk
      · exact ⟨rfl, rfl, by
          simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
          change curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.encodeRaw v).length) ≤ cap
          omega⟩
    · exact ⟨rfl, by change (V1State.encodeRaw v).length < 2 ^ 63; omega⟩

/-! ## 3. `B68..B73`: Repeated `ChainEpochPB` Encoding Loop -/

private theorem b69_one_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner epPtr : BitVec 64} {cap rem : Nat}
    {curBs : List (BitVec 8)} (e : ChainEpochPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit_e : curBs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 68
      [.i64 (BitVec.ofNat 64 rem), .i64 epPtr, .i64 selfPtr,
        .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
      (ChainEpochPBOwn m.Block epPtr dq e ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 69
      [.i64 epPtr, .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 (BitVec.ofNat 64 rem),
        .i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
      (ChainEpochPBOwn m.Block epPtr dq e ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have he_len := encodeMessage_length ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  have he_ge2 := encodeMessage_len_ge_two ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  open_vec_push bufPtr cap hvf curBs; pq_enter; pq_steps
  rw [show (BitVec.zeroExtend 64 0x1a#32).truncate 32 = 0x1a#32 by decide]
  close_vec_byte curBs, 0x1a#8, hvf
  pq_call_enc (deps.fnSpec_encLen_14 epPtr e)
  · pq_steps
    pq_call_var deps, (BitVec.ofNat 64 (ChainEpochPB.encodedLen e)),
      (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x1a#8])
    · set cur1 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e))
      have he_msg : curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e =
          cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
            encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv := by
        unfold encodeMessage; rw [encodeKey_3_lenDelim]
        change curBs ++ ([0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e)) ++
          (encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
            encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv)) = _
        simp only [cur1, List.append_assoc]
      dsimp only [ChainEpochPBOwn]; pq_pure_left hep_p
      have hpack_ep : (OptEpochDirectionPBOwn m.Block epPtr dq e.send ∗
          OptEpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq e.recv) ⊢
          ChainEpochPBOwn m.Block epPtr dq e := by
        dsimp only [ChainEpochPBOwn]; exact pure_sepConj_intro_left hep_p Entails.rfl
      have hb72 : ∀ (curS : List (BitVec 8)),
          curS = cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 72
            [.i64 epPtr, .i64 (BitVec.ofNat 64 rem), .i64 selfPtr,
              .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
            (OptEpochDirectionPBOwn m.Block epPtr dq e.send ∗
              OptEpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq e.recv ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curS ∗ Frame) tailPost := by
        intro curS hcurS
        refine wp_peek_optEpochDir (epPtr + 0x38#64) dq e.recv (by sep_frame; exact Entails.rfl)
          fun _ _ heqR hrRep => ?_
        pq_enter; pq_steps
        cases hrecv : e.recv with
        | none =>
          rw [hrecv] at heqR hrRep hpack_ep; dsimp only [Option.isNone] at heqR
          rw [heqR]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          pq_sep_rw [hrRep]; pq_sep_rw [hpack_ep]
          rw [he_msg, ← hcurS, hrecv] at hk; simp only [encodeOptMessage, List.append_nil] at hk
          exact pq_conseq (by sep_perm) hk
        | some rd =>
          rw [hrecv] at heqR hrRep hpack_ep; dsimp only [Option.isNone] at heqR
          rw [heqR]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          pq_sep_rw [hrRep]; dsimp only [OptEpochDirectionPBOwn] at hpack_ep ⊢; pq_enter
          pq_call_dyn1 (deps.fnSpec_epochDir 2#32 (epPtr + 0x38#64) (ab 0 + 12#64) bufPtr rd cap curS)
          · pq_steps; pq_sep_rw [hpack_ep]
            rw [he_msg, ← hcurS, hrecv] at hk; dsimp only [encodeOptMessage] at hk
            exact pq_conseq (by sep_perm) hk
          · exact ⟨by decide, rfl, rfl, by decide, by decide, by
              have hfit' : (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap := by
                rw [List.length_append]; exact hfit_e
              rw [he_msg, ← hcurS, hrecv] at hfit'; dsimp only [encodeOptMessage] at hfit'
              rw [List.length_append] at hfit'; exact hfit'⟩
      refine wp_peek_optEpochDir epPtr dq e.send (by sep_frame; exact Entails.rfl)
        fun _ _ heqS hsRep => ?_
      pq_steps
      cases hsend : e.send with
      | none =>
        rw [hsend] at heqS hsRep; dsimp only [Option.isNone] at heqS
        rw [heqS]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        pq_sep_rw [hsRep]
        have hnext := hb72 cur1 (by rw [hsend]; simp [encodeOptMessage])
        rw [hsend] at hnext; exact pq_conseq (by sep_perm) hnext
      | some sd =>
        rw [hsend] at heqS hsRep; dsimp only [Option.isNone] at heqS
        rw [heqS]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        pq_sep_rw [hsRep]; dsimp only [OptEpochDirectionPBOwn]; pq_enter
        pq_call_dyn1 (deps.fnSpec_epochDir 1#32 epPtr (ab 0 + 12#64) bufPtr sd cap cur1)
        · pq_steps
          have hnext := hb72 (cur1 ++ encodeMessage EpochDirectionPB.encodeRaw 1#32 sd) (by rw [hsend]; rfl)
          rw [hsend] at hnext; dsimp only [OptEpochDirectionPBOwn] at hnext
          exact pq_conseq (by sep_perm) hnext
        · exact ⟨by decide, rfl, rfl, by decide, by decide, by
            have hfit' : (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap := by
              rw [List.length_append]; exact hfit_e
            rw [he_msg, hsend] at hfit'; dsimp only [encodeOptMessage] at hfit'
            simp only [List.length_append] at hfit'; omega⟩
    · exact ⟨rfl, rfl, by
        simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
        change curBs.length + 1 + varintLen (BitVec.ofNat 64 (ChainEpochPB.encodeRaw e).length) ≤ cap
        omega⟩
  · exact ⟨rfl, by change (ChainEpochPB.encodeRaw e).length < 2 ^ 63; omega⟩

private theorem b69_epoch_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner : BitVec 64} {cap : Nat}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap) :
    ∀ (rest : List ChainEpochPB) (e : ChainEpochPB) (epPtr : BitVec 64)
      (curBs : List (BitVec 8)) (Frame : SepProp),
      (rest.length + 1) * 112 < 2 ^ 63 →
      curBs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest)).length ≤ cap →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 75
        [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
        (ChainEpochPBOwn m.Block epPtr dq e ∗ ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq rest ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
            (curBs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest)) ∗ Frame)
        tailPost →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 69
        [.i64 epPtr, .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 (BitVec.ofNat 64 ((rest.length + 1) * 112)),
          .i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
        (ChainEpochPBOwn m.Block epPtr dq e ∗ ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq rest ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro e epPtr curBs Frame _ hfit hk
    have hrep_eq : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 [e] =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e := by unfold encodeRepeatedMessage; simp
    refine pq_conseq (by sep_perm)
      (b69_one_epoch_ok deps (curBs := curBs)
        (Frame := ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq [] ∗ Frame)
        e hvf (by rw [hrep_eq] at hfit; exact hfit) ?_)
    pq_enter
    rw [show ConditionHolds .EQ (subPState (BitVec.ofNat 64 (([].length + 1) * 112)) 0x70#64) = true by decide]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    rw [hrep_eq] at hk; exact pq_conseq (by sep_perm) hk
  | cons e' rest' ih =>
    intro e epPtr curBs Frame hrem hfit hk
    have hrep_eq : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: e' :: rest') =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e ++
          encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e' :: rest') := rfl
    refine pq_conseq (by sep_perm)
      (b69_one_epoch_ok deps (curBs := curBs)
        (Frame := ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq (e' :: rest') ∗ Frame)
        e hvf (by rw [hrep_eq, List.length_append] at hfit; omega) ?_)
    pq_enter; rw [sub_112_eq_false (by simp) hrem]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    have hlen' : (e' :: rest').length = rest'.length + 1 := rfl
    rw [bv64_sub_112 hrem, hlen']
    dsimp only [ChainEpochPBSliceOwn]
    refine pq_conseq (by sep_perm) (ih e' (epPtr + 0x70#64)
      (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e)
      (ChainEpochPBOwn m.Block epPtr dq e ∗ Frame) (by omega)
      (by rw [List.length_append]; rw [hrep_eq, List.length_append] at hfit; omega) ?_)
    rw [List.append_assoc, ← hrep_eq]; dsimp only [ChainEpochPBSliceOwn] at hk
    exact pq_conseq (by sep_perm) hk

/-! ## 4. `B58..B83`: `Option<ChainPB>` Encoding -/

theorem b58_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wChain wInner : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (optChain : Option ChainPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hwChain : ConditionHolds .EQ (addPState wChain 1#64) = optChain.isNone)
    (hfit : curBs.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optChain).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 84
      [.i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64), .i64 selfPtr]
      (OptChainPBOwn m.Block (selfPtr + 0x30#64) dq optChain ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeOptMessage ChainPB.encodeRaw 2#32 optChain) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 58
      [.i64 wChain, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x30#64),
        .i64 selfPtr, .i64 (selfPtr + 0x80#64)]
      (OptChainPBOwn m.Block (selfPtr + 0x30#64) dq optChain ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  pq_enter
  cases optChain with
  | none =>
    dsimp only [Option.isNone] at hwChain; rw [hwChain]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    simp only [encodeOptMessage, List.append_nil] at hk
    exact pq_conseq (by sep_perm) hk
  | some ch =>
    dsimp only [Option.isNone] at hwChain; rw [hwChain]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    dsimp only [OptChainPBOwn, encodeOptMessage] at hfit hk ⊢
    have hch_len := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hch_ge2 := encodeMessage_len_ge_two ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hcap63 := hvf.2.1
    open_vec_push bufPtr cap hvf curBs; pq_enter; pq_steps
    close_vec_byte curBs, 0x12#8, hvf
    pq_call_enc (deps.fnSpec_encLen_19 (selfPtr + 0x30#64) ch)
    · pq_steps
      pq_call_var deps, (BitVec.ofNat 64 (ChainPB.encodedLen ch)),
        (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x12#8])
      · set cur1 := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))
        have hch_msg : curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch =
            cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
              encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
              encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params := by
          unfold encodeMessage; rw [encodeKey_2_lenDelim]
          change curBs ++ ([0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch)) ++
            (encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
              encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
              encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params)) = _
          simp only [cur1, List.append_assoc]
        have hch_fit : (curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch).length ≤ cap := by
          rw [List.length_append]; exact hfit
        dsimp only [ChainPBOwn]; pq_exists lCap; pq_exists lBuf; pq_pure_left hlP
        have ha38 : (selfPtr + 0x30#64) + 8#64 = selfPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
        have ha40 : (selfPtr + 0x30#64) + 0x10#64 = selfPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
        have ha48 : (selfPtr + 0x30#64) + 0x18#64 = selfPtr + 0x48#64 := by rw [BitVec.add_assoc]; rfl
        have ha60 : (selfPtr + 0x30#64) + 0x30#64 = selfPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
        have ha68 : (selfPtr + 0x30#64) + 0x38#64 = selfPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
        have ha70 : (selfPtr + 0x30#64) + 0x40#64 = selfPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
        have ha7c : (selfPtr + 0x30#64) + 0x4c#64 = selfPtr + 0x7c#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha38, ha40, ha48, ha60, ha68, ha70, ha7c]
        let linksMem : SepProp :=
          if lCap = 0 then emp
          else ChainEpochPBSliceOwn m.Block lBuf dq ch.links ∗
            (if dq = .full then
              ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
              m.Block lBuf (lCap * 112) else emp)
        let chMem : SepProp :=
          ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
          ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗ linksMem ∗
          SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
          ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
          ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
          OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
          ptsToU32 (selfPtr + 0x7c#64) dq ch.direction
        have hpack_ch : chMem ⊢ ChainPBOwn m.Block (selfPtr + 0x30#64) dq ch := by
          dsimp only [chMem, linksMem]
          rw [← ha38, ← ha40, ← ha48, ← ha60, ← ha68, ← ha70, ← ha7c]
          exact pack_chainPBOwn hlP
        -- B82: ch.params (field 6)
        have hb82 : ∀ (curP : List (BitVec 8)),
            curP = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
              encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 82
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (chMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curP ∗ Frame) tailPost := by
          intro curP hcurP; dsimp only [chMem] at hpack_ch ⊢
          cases hpar : ch.params with
          | none =>
            dsimp only [OptChainParamsPBOwn]; pq_exists tail; pq_pure_left htp; pq_enter; pq_steps
            rw [show ConditionHolds .NE (subPState 0#32 1#32) = true by decide]
            refine ⟨fun _ => ?_, Bool.noConfusion⟩
            pq_sep_rw [show (ptsToU32 (selfPtr + 0x70#64) dq 0#32 ∗ ptsTo ((selfPtr + 0x70#64) + 4#64) dq tail) ⊢
                OptChainParamsPBOwn (selfPtr + 0x70#64) dq none by
              dsimp only [OptChainParamsPBOwn]; exact pack_ex_pure tail htp Entails.rfl]
            rw [hpar] at hpack_ch; pq_sep_rw [hpack_ch]
            rw [hch_msg, ← hcurP, hpar] at hk; simp only [encodeOptMessage, List.append_nil] at hk
            exact pq_conseq (by sep_perm) hk
          | some p =>
            dsimp only [OptChainParamsPBOwn]; pq_pure_left htp
            have ha74 : (selfPtr + 0x70#64) + 4#64 = selfPtr + 0x74#64 := by rw [BitVec.add_assoc]; rfl
            have ha78 : (selfPtr + 0x70#64) + 8#64 = selfPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha74, ha78]; pq_enter; pq_steps
            rw [show ConditionHolds .NE (subPState 1#32 1#32) = false by decide]
            refine ⟨Bool.noConfusion, fun _ => ?_⟩
            have hpair := ptsToU32_pair_eq_u64 (selfPtr + 0x74#64) dq p.maxJump p.maxOooKeys
            rw [show (selfPtr + 0x74#64) + 4#64 = selfPtr + 0x78#64 by rw [BitVec.add_assoc]; rfl] at hpair
            pq_sep_rw [Entails.of_eq hpair]; pq_enter; pq_steps
            pq_call_cp deps, 6#32, p, (ab 0 + 12#64), bufPtr, cap, curP
            · pq_steps; pq_sep_rw [Entails.of_eq hpair.symm]
              pq_sep_rw [show (ptsToU32 (selfPtr + 0x70#64) dq 1#32 ∗
                  ptsToU32 (selfPtr + 0x74#64) dq p.maxJump ∗ ptsToU32 (selfPtr + 0x78#64) dq p.maxOooKeys) ⊢
                  OptChainParamsPBOwn (selfPtr + 0x70#64) dq (some p) by
                dsimp only [OptChainParamsPBOwn]; rw [ha74, ha78]; exact pure_sepConj_intro_left htp Entails.rfl]
              rw [hpar] at hpack_ch; pq_sep_rw [hpack_ch]
              rw [hch_msg, ← hcurP, hpar] at hk; dsimp only [encodeOptMessage] at hk
              exact pq_conseq (by sep_perm) hk
            · exact ⟨by decide, by simpa using append32_trunc32 p.maxOooKeys p.maxJump,
                by simpa using append32_lsr32_trunc32 p.maxOooKeys p.maxJump,
                rfl, by decide, by decide, by
                  rw [hch_msg, ← hcurP, hpar] at hch_fit; dsimp only [encodeOptMessage] at hch_fit
                  rw [List.length_append] at hch_fit; exact hch_fit⟩
        -- B79: ch.sendEpoch (field 5, 0x28)
        have hb79 : ∀ (curSE : List (BitVec 8)),
            curSE = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++ encodeBytesField 4#32 ch.nextRoot →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 79
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (chMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curSE ∗ Frame) tailPost := by
          intro curSE hcurSE; dsimp only [chMem] at hb82 ⊢
          have hfitSE : curSE.length + (encodeUint64Field 5#32 ch.sendEpoch).length ≤ cap := by
            rw [hch_msg, ← hcurSE] at hch_fit; simp only [List.length_append] at hch_fit; omega
          pq_enter
          step_u64_field deps ab bufPtr cap hvf 5#32, 0x28#8, ch.sendEpoch, curSE, (rw [hcurSE]), hfitSE, hb82
        -- B75: ch.nextRoot (field 4, 0x22)
        have hb75 : ∀ (curNR : List (BitVec 8)),
            curNR = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 75
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (chMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curNR ∗ Frame) tailPost := by
          intro curNR hcurNR; dsimp only [chMem]
          have hfitNR : curNR.length + (encodeBytesField 4#32 ch.nextRoot).length ≤ cap := by
            rw [hch_msg, ← hcurNR] at hch_fit; simp only [List.length_append] at hch_fit; omega
          step_bytes_field deps m dq ab bufPtr cap hvf hcap63 hnil
            (selfPtr + 0x48#64), (selfPtr + 0x50#64), (selfPtr + 0x58#64),
            ch.nextRoot, 4#32, 0x22#8, curNR, hfitNR,
            (exact pq_conseq (by dsimp only [chMem]; sep_perm)
              (hb79 curNR (by rw [hcurNR, hnil, encodeBytesField_zero, List.append_nil]))),
            (exact pq_conseq (by dsimp only [chMem]; sep_perm)
              (hb79 (curNR ++ encodeBytesField 4#32 ch.nextRoot) (by rw [hcurNR])))
        -- B66: ch.links (field 3, 0x1a)
        have hb66 : ∀ (curL : List (BitVec 8)),
            curL = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 66
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (chMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curL ∗ Frame) tailPost := by
          intro curL hcurL; dsimp only [chMem]; pq_enter; pq_steps; pq_branch_bv hln0
          · have hlen0 : ch.links.length = 0 := by
              have ht := congrArg BitVec.toNat (beq_iff_eq.mp hln0); simp only [BitVec.toNat_ofNat] at ht; omega
            have hnil : ch.links = [] := List.eq_nil_of_length_eq_zero hlen0
            exact pq_conseq (by dsimp only [chMem]; sep_perm)
              (hb75 curL (by rw [hcurL, hnil]; simp [encodeRepeatedMessage]))
          · have hlen_nz : ch.links.length ≠ 0 := fun h => by rw [h] at hln0; simp at hln0
            cases hls : ch.links with
            | nil => exact absurd (by simp [hls]) hlen_nz
            | cons e rest =>
              have hlCap_nz : lCap ≠ 0 := by rw [hls] at hlP; simp only [List.length_cons] at hlP; omega
              have hrem : (rest.length + 1) * 112 < 2 ^ 63 := by
                rw [hls] at hlP; simp only [List.length_cons] at hlP; omega
              have hlinks_eq : linksMem =
                  (ChainEpochPBOwn m.Block lBuf dq e ∗ ChainEpochPBSliceOwn m.Block (lBuf + 0x70#64) dq rest ∗
                    (if dq = .full then
                      ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
                      m.Block lBuf (lCap * 112) else emp)) := by
                dsimp only [linksMem]; rw [ite_eq_right (fun h => absurd h hlCap_nz), hls]
                dsimp only [ChainEpochPBSliceOwn]; rw [sepConj_assoc]
              rw [hlinks_eq]; pq_enter; pq_steps
              rw [show (e :: rest).length = rest.length + 1 from rfl, bv64_mul_112_shl hrem]
              refine pq_conseq (by sep_perm)
                (b69_epoch_loop_ok deps (selfPtr := selfPtr) (outVecPtr := outVecPtr) (wInner := wInner)
                  hvf rest e lBuf curL _ hrem
                  (by rw [hch_msg, ← hcurL, hls] at hch_fit; simp only [List.length_append] at hch_fit; omega) ?_)
              have hnext := hb75 (curL ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest))
                (by rw [hcurL, hls])
              dsimp only [chMem] at hnext; rw [hlinks_eq, hls] at hnext; rw [hls]
              exact pq_conseq (by sep_perm) hnext
        -- B63: ch.currentEpoch (field 2, 0x10)
        have hb63 : ∀ (curCE : List (BitVec 8)),
            curCE = cur1 ++ encodeInt32Field 1#32 ch.direction →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 63
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (chMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curCE ∗ Frame) tailPost := by
          intro curCE hcurCE; dsimp only [chMem] at hb66 ⊢
          have hfitCE : curCE.length + (encodeUint64Field 2#32 ch.currentEpoch).length ≤ cap := by
            rw [hch_msg, ← hcurCE] at hch_fit; simp only [List.length_append] at hch_fit; omega
          pq_enter
          step_u64_field deps ab bufPtr cap hvf 2#32, 0x10#8, ch.currentEpoch, curCE, (rw [hcurCE]), hfitCE, hb66
        -- B60 epilogue: ch.direction (field 1, 0x08)
        dsimp only [chMem] at hb63
        have hfitDir : cur1.length + (encodeInt32Field 1#32 ch.direction).length ≤ cap := by
          rw [hch_msg] at hch_fit; simp only [List.length_append] at hch_fit; omega
        step_i32_field deps ab bufPtr cap hvf 1#32, 0x08#8, ch.direction, cur1, skip, hfitDir, hb63
      · exact ⟨rfl, rfl, by
          simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
          change curBs.length + 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodeRaw ch).length) ≤ cap
          omega⟩
    · exact ⟨rfl, by change (ChainPB.encodeRaw ch).length < 2 ^ 63; omega⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecChain
