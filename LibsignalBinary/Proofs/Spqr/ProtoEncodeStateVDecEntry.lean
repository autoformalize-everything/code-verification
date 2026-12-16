/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.High.Fuse
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecChain

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 Entry & `VersionNegotiation` (`ProtoEncodeStateVDecEntry`)

Verifies `B0..B57` of `pqEncIR` (`ProofLib.VDec.V2`):
- `b30_vn_encode_ok`: `VersionNegotiationPB` encoding (`B30..B57`),
- `b0_encode_to_vec_ok`: whole-function `FnV2OkWith (AllocaBaseBoundsOk pqEncIR.allocas)` (`B0..B29`,
  `B37`), composing `b30_vn_encode_ok`, `b58_chain_ok`, `b84_v1_ok`, and `b87_epilogue_ok`,
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecEntry

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  addPState subPState ptsToUninit_add ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB VersionNegotiationPB ChainPB V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeInt32Field encodeBytesField
  encodeMessage encodeOptMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen i32VarintFieldEncodedLen varintLen_bounds
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn OptChainParamsPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecJtAtom SpqrByteVecCapOwn uninit_split_at encodeMessage_length
  spqrByteVecCapOwn_zero_to_own spqrByteVecCapOwn_pos_to_own
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_slice
  bv64_len_toNat bv64_dst_bound
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed req_le_max_of_phys_avail
  encodeMessage_len_ge_two encodeState_eq encodeState_len_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (FnV2OkWith)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  pqEncIR pqEncCfg PqEncWP PqEncDeps pq_conseq pq_bupd
  pq_call_encLen pq_call_varint pq_call_memcpy pq_call_chainParams pq_call_shim pq_call_alloc
  pack_ex_pure pack_byteVec
  encodeVarint_length_eq encodeKey_2_varint encodeKey_3_varint encodeKey_1_lenDelim
  encodeInt32Field_zero encodeBytesField_zero encodeBytesField_ne_zero sext32_trunc32
  hw_varint_vdec_bv hw_i32_field_len_vdec hw_u32_maxjump_len_vdec
  ls_msg_wrap cs_add_ofNat sub_hi_false
  wp_pull_ex wp_pull_pure wp_peek_opt_niche1 wp_peek_vec_head wp_peek_v1State
  V1Word0Spec b87_epilogue_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecChain (
  ptsToU32_pair_eq_u64 append32_trunc32 append32_lsr32_trunc32 pack_chainPBOwn
  b58_chain_ok b84_v1_ok
)
open VDec.IR (Val allocasUninit)
open VDec.V2 (abiValsOfVals)

/-! ## 1. Pure `VersionNegotiationPB` / `ChainParamsPB` Length & V2 Peek Helpers -/

private theorem hw_u32_field_len_vdec {v : BitVec 32} (hv : v ≠ 0#32) :
    BitVec.ofNat 64 (varintLen (v.zeroExtend 64)) + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [← BitVec.ofNat_add]; unfold u32VarintFieldEncodedLen; simp [hv, Nat.add_comm]

private theorem encodeUint32Field_len (tag v : BitVec 32) (htag : tag = 1#32 ∨ tag = 2#32) :
    (encodeUint32Field tag v).length = u32VarintFieldEncodedLen v := by
  unfold encodeUint32Field u32VarintFieldEncodedLen
  by_cases hv : v = 0#32
  · simp [hv]
  · simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte, hv, List.length_append,
      encodeVarint_length_eq]
    rcases htag with rfl | rfl <;> simp [show encodeKey 1#32 .varint = [0x08#8] by decide,
      show encodeKey 2#32 .varint = [0x10#8] by decide]

private theorem encodeInt32Field_len (tag v : BitVec 32) (htag : tag = 2#32 ∨ tag = 3#32) :
    (encodeInt32Field tag v).length = i32VarintFieldEncodedLen v := by
  unfold encodeInt32Field i32VarintFieldEncodedLen
  by_cases hv : v = 0#32
  · simp [hv]
  · simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte, hv, List.length_append,
      encodeVarint_length_eq]
    rcases htag with rfl | rfl <;> simp [encodeKey_2_varint, encodeKey_3_varint]

private theorem varintLen_lt_23 {n : Nat} (hn : n < 23) : varintLen (BitVec.ofNat 64 n) = 1 :=
  (by decide : ∀ k : Fin 23, varintLen (BitVec.ofNat 64 k.val) = 1) ⟨n, hn⟩

private theorem chainParams_msg_len (p : ChainParamsPB) :
    (encodeMessage ChainParamsPB.encodeRaw 4#32 p).length =
      (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by
  rw [encodeMessage_length ChainParamsPB.encodeRaw 4#32 p ⟨by decide, by decide⟩]
  have hraw : (ChainParamsPB.encodeRaw p).length =
      u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw
    rw [List.length_append, encodeUint32Field_len 1#32 p.maxJump (Or.inl rfl),
      encodeUint32Field_len 2#32 p.maxOooKeys (Or.inr rfl)]
  have hb1 : u32VarintFieldEncodedLen p.maxJump ≤ 11 := by
    unfold u32VarintFieldEncodedLen; split <;> [omega; (have := (varintLen_bounds (p.maxJump.zeroExtend 64)).2; omega)]
  have hb2 : u32VarintFieldEncodedLen p.maxOooKeys ≤ 11 := by
    unfold u32VarintFieldEncodedLen; split <;> [omega; (have := (varintLen_bounds (p.maxOooKeys.zeroExtend 64)).2; omega)]
  rw [hraw, varintLen_lt_23 (by omega)]; omega

private theorem vn_encodeRaw_len (vn : VersionNegotiationPB) :
    (VersionNegotiationPB.encodeRaw vn).length =
      (encodeBytesField 1#32 vn.authKey).length + i32VarintFieldEncodedLen vn.direction +
      i32VarintFieldEncodedLen vn.minVersion +
      (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length := by
  unfold VersionNegotiationPB.encodeRaw
  simp only [List.length_append, encodeInt32Field_len 2#32 vn.direction (Or.inl rfl),
    encodeInt32Field_len 3#32 vn.minVersion (Or.inr rfl)]

private theorem authKey_field_len_ne {bs : List (BitVec 8)} (hne : bs.length ≠ 0) :
    (encodeBytesField 1#32 bs).length = 1 + varintLen (BitVec.ofNat 64 bs.length) + bs.length := by
  rw [encodeBytesField_ne_zero 1#32 bs hne, encodeKey_1_lenDelim]
  simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]

private theorem authKey_len_bv_eq {bs : List (BitVec 8)} (hne : bs.length ≠ 0) :
    BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 bs.length)) + 1#64 =
      BitVec.ofNat 64 (encodeBytesField 1#32 bs).length := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1
  have := authKey_field_len_ne hne; omega

private theorem wp_peek_optVn {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option VersionNegotiationPB)
    (hperm : P ⊢ OptVersionNegotiationPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptVersionNegotiationPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptVersionNegotiationPBOwn block p dq) 48 rfl
    (fun vn hk' => wp_pull_ex fun pad =>
      wp_peek_vec_head p dq vn.authKey fun cap r hcap hr =>
        hk' cap r hcap (Entails.trans hr (sepExists_intro (fun x =>
          ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ x.length = 4⌝ ∗ SpqrByteVecOwn block p dq vn.authKey ∗
          OptChainParamsPBOwn (p + 0x18#64) dq vn.chainParams ∗
          ptsToU32 (p + 0x24#64) dq vn.direction ∗ ptsToU32 (p + 0x28#64) dq vn.minVersion ∗
          ptsTo (p + 0x2c#64) dq x) pad)))
    hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

private theorem wp_peek_optChain {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ChainPB)
    (hperm : P ⊢ OptChainPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ConditionHolds .NE (addPState w 1#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptChainPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptChainPBOwn block p dq) 80 rfl
    (fun ch hk' => wp_pull_ex fun lCap => wp_pull_ex fun lBuf => wp_pull_pure fun hp =>
      Entails.trans (by sep_perm) (hk' lCap _ (by omega) (pack_chainPBOwn hp)))
    hperm (fun w r h1 h2 _ _ _ _ hr => hk w r h1 h2 hr)

private theorem wp_peek_optInner {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PqRatchetState.Inner)
    (hperm : P ⊢ OptPqRatchetInnerPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (match opt with | none => w = nicheMinus3Word | some (.v1 v) => V1Word0Spec v w) →
      ConditionHolds .NE (addPState w 3#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptPqRatchetInnerPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk nicheMinus3Word (ptsTo (p + 8#64) dq tail) rfl (by decide)
        (by dsimp only [OptPqRatchetInnerPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some inner =>
    cases inner with | v1 v =>
    refine wp_peek_v1State p dq v (by sep_frame; exact Entails.rfl) fun w vrest hw hvrep => ?_
    have hne3 : ConditionHolds .NE (addPState w 3#64) = true := by
      have heq3 := hw.1; rw [VDec.High.fuse_add_EQ] at heq3
      rw [VDec.High.fuse_add_NE, bne_iff_ne]; exact beq_eq_false_iff_ne.mp heq3
    exact hk w vrest hw hne3 hvrep

private theorem wp_peek_optCp {Q : SepProp} {P Frame : SepProp} (p : BitVec 64) (dq : Dfrac)
    (opt : Option ChainParamsPB)
    (hperm : P ⊢ OptChainParamsPBOwn p dq opt ∗ Frame)
    (hk : ∀ (rest : SepProp),
      ((ptsToU32 p dq (match opt with | none => 0#32 | some _ => 1#32) ∗ rest) ⊢
        OptChainParamsPBOwn p dq opt) →
      (ptsToU32 p dq (match opt with | none => 0#32 | some _ => 1#32) ∗ rest ∗ Frame) ⊢ Q) :
    P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptChainParamsPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk (ptsTo (p + 4#64) dq tail)
        (by dsimp only [OptChainParamsPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some cp =>
    refine wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk (ptsToU32 (p + 4#64) dq cp.maxJump ∗ ptsToU32 (p + 8#64) dq cp.maxOooKeys)
        (by dsimp only [OptChainParamsPBOwn]; exact pure_sepConj_intro_left hp Entails.rfl))

private theorem pack_vecCap_empty {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    (hvf : VecCapFacts hdrPtr bufPtr cap) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗
      (if cap = 0 then emp else ptsToUninit bufPtr cap)) ⊢
      SpqrByteVecCapOwn hdrPtr bufPtr cap [] := by
  unfold SpqrByteVecCapOwn
  refine pure_sepConj_intro_left ⟨hvf.1, Nat.zero_le _, hvf.2.1, hvf.2.2.1, hvf.2.2.2⟩ ?_
  have hbuf : (if cap = 0 then emp else ptsToUninit bufPtr cap) ⊢
      (if cap = 0 then emp else ptsTo bufPtr .full [] ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
          (cap - ([] : List (BitVec 8)).length)) := by
    split
    · exact Entails.rfl
    · simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
      exact Entails.trans (by sep_perm : ptsToUninit bufPtr cap ⊢ emp ∗ ptsToUninit bufPtr cap)
        (sepConj_mono_left _ (Entails.of_eq (AtomSep.ptsTo_nil bufPtr .full).symm))
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hbuf))

private theorem bit63_ofNat_lt62 {n : Nat} (hn : n < 2 ^ 62) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  simp only [BitVec.getLsbD_ofNat, show (63 < 64) = true by decide]
  exact Nat.testBit_lt_two_pow (by omega)

/-- Shared `ChainParamsPB` `maxJump` / `maxOooKeys` length-pair unpack & branch (`B34` and `B6`). -/
local macro "step_cp_len_pair" p:ident hcp:ident hbNz:ident hbZ:ident : tactic => do
  let selfPtr := Lean.mkIdent `selfPtr; let dq := Lean.mkIdent `dq; let vn := Lean.mkIdent `vn
  `(tactic| (
    rw [$hcp:term]; dsimp only [OptChainParamsPBOwn]; pq_pure_left htp
    have ha1c : ($selfPtr + 0x18#64) + 4#64 = $selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
    have ha20 : ($selfPtr + 0x18#64) + 8#64 = $selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1c, ha20]
    have hpair := ptsToU32_pair_eq_u64 ($selfPtr + 0x1c#64) $dq ($p).maxJump ($p).maxOooKeys
    rw [show ($selfPtr + 0x1c#64) + 4#64 = $selfPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl] at hpair
    pq_sep_rw [Entails.of_eq hpair]; pq_enter; pq_steps
    have hpack_par : (ptsToU32 ($selfPtr + 0x18#64) $dq 1#32 ∗
        ptsToU32 ($selfPtr + 0x1c#64) $dq ($p).maxJump ∗
        ptsToU32 ($selfPtr + 0x20#64) $dq ($p).maxOooKeys) ⊢
        OptChainParamsPBOwn ($selfPtr + 0x18#64) $dq ($vn).chainParams := by
      rw [$hcp:term]; dsimp only [OptChainParamsPBOwn]; rw [ha1c, ha20]
      exact pure_sepConj_intro_left htp Entails.rfl
    rw [append32_trunc32, append32_lsr32_trunc32]
    pq_branch_bv hj0
    · pq_sep_rw [Entails.of_eq hpair.symm]; pq_sep_rw [hpack_par]
      have hjz : ($p).maxJump = 0#32 := beq_iff_eq.mp hj0
      pq_enter; rw [show (($p).maxOooKeys.zeroExtend 64).truncate 32 = ($p).maxOooKeys by bv_omega]
      pq_branch_bv ho_ne
      · exact pq_conseq (by sep_perm)
          ($hbNz 2 (by simp [u32VarintFieldEncodedLen, hjz]) (fun h => by rw [h] at ho_ne; simp at ho_ne))
      · exact pq_conseq (by sep_perm)
          ($hbZ 2 (by simp [u32VarintFieldEncodedLen, hjz])
            (by by_contra h; exact absurd (bne_iff_ne.mpr h) (by simp [ho_ne])))
    · pq_sep_rw [Entails.of_eq hpair.symm]; pq_sep_rw [hpack_par]
      have hjne : ($p).maxJump ≠ 0#32 := fun h => by rw [h] at hj0; simp at hj0
      pq_enter; rw [hw_varint_vdec_bv, hw_u32_maxjump_len_vdec hjne]
      rw [show (($p).maxOooKeys.zeroExtend 64).truncate 32 = ($p).maxOooKeys by bv_omega]
      pq_branch_bv ho0
      · exact pq_conseq (by sep_perm) ($hbZ _ rfl (beq_iff_eq.mp ho0))
      · exact pq_conseq (by sep_perm) ($hbNz _ rfl (fun h => by rw [h] at ho0; simp at ho0))))

/-- Shared `wp_peek_optCp` branch for `minVersion` zero (`isEq=1`) / nonzero (`isEq=0`). -/
local macro "step_optCp_branch" isEq:num "," hasTag:num ","
    hbNone:ident "," hbSome:ident "," rwExtra:tactic : tactic => do
  let selfPtr := Lean.mkIdent `selfPtr; let dq := Lean.mkIdent `dq
  let vn := Lean.mkIdent `vn; let cpTag := Lean.mkIdent `cpTag
  let noneCond ← if isEq.getNat == 1 then
      `(tactic| (rw [show ConditionHolds .EQ (subPState (0#32) 1#32) = false by decide]
                 refine ⟨Bool.noConfusion, fun _ => ?_⟩))
    else
      `(tactic| (rw [show ConditionHolds .NE (subPState (0#32) 1#32) = true by decide]
                 refine ⟨fun _ => ?_, Bool.noConfusion⟩))
  let someCond ← if isEq.getNat == 1 then
      `(tactic| (rw [show ConditionHolds .EQ (subPState (1#32) 1#32) = true by decide]
                 refine ⟨fun _ => ?_, Bool.noConfusion⟩))
    else
      `(tactic| (rw [show ConditionHolds .NE (subPState (1#32) 1#32) = false by decide]
                 refine ⟨Bool.noConfusion, fun _ => ?_⟩))
  let tagNone ← if hasTag.getNat == 1 then
      `(tactic| (have htag : $cpTag = 0#32 := by simp [$cpTag:term, hcp]
                 rw [htag] at $hbNone:ident))
    else `(tactic| skip)
  let tagSome ← if hasTag.getNat == 1 then
      `(tactic| (have htag : $cpTag = 1#32 := by simp [$cpTag:term, hcp]
                 rw [htag] at $hbSome:ident))
    else `(tactic| skip)
  `(tactic| (
    refine wp_peek_optCp ($selfPtr + 0x18#64) $dq ($vn).chainParams (by sep_perm) fun _ hcpRep => ?_
    pq_enter; pq_steps; $rwExtra
    cases hcp : ($vn).chainParams with
    | none =>
      $noneCond
      rw [hcp] at hcpRep; pq_sep_rw [hcpRep]; $tagNone
      rw [hcp] at $hbNone:ident; exact pq_conseq (by sep_perm) ($hbNone rfl)
    | some p =>
      $someCond
      rw [hcp] at hcpRep; pq_sep_rw [hcpRep]; $tagSome
      rw [hcp] at $hbSome:ident; exact pq_conseq (by sep_perm) ($hbSome p rfl)))

/-! ## 2. `B30..B57`: `VersionNegotiationPB` Encoding -/

private theorem b30_vn_encode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wChain wInner : BitVec 64} {cap : Nat}
    (vn : VersionNegotiationPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 58
      [.i64 wChain, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x30#64),
        .i64 selfPtr, .i64 (selfPtr + 0x80#64)]
      (ptsToUninit (ab 0) 12 ∗
        VersionNegotiationPBOwn m.Block selfPtr dq vn ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 30
      [.i64 selfPtr, .i64 bufPtr, .i64 outVecPtr, .i64 wChain, .i64 wInner,
        .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
      (ptsToUninit (ab 0) 12 ∗
        VersionNegotiationPBOwn m.Block selfPtr dq vn ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [] ∗ Frame) tailPost := by
  have hvn_mlen := encodeMessage_length VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
  have hvn_ge2 := encodeMessage_len_ge_two VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
  have hcap63 := hvf.2.1
  set akLen := (encodeBytesField 1#32 vn.authKey).length
  set dirLen := i32VarintFieldEncodedLen vn.direction
  set mvLen := i32VarintFieldEncodedLen vn.minVersion
  set cpLen := (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length
  have hraw_len : (VersionNegotiationPB.encodeRaw vn).length = akLen + dirLen + mvLen + cpLen :=
    vn_encodeRaw_len vn
  dsimp only [VersionNegotiationPBOwn]; pq_exists vPad; pq_pure_left hvP
  let vnTail : SepProp := OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
    ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗ ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗
    ptsTo (selfPtr + 0x2c#64) dq vPad
  let vnMem : SepProp := ptsToUninit (ab 0) 12 ∗ SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗ vnTail
  have hpack_vn : (SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗ vnTail) ⊢
      VersionNegotiationPBOwn m.Block selfPtr dq vn := by
    dsimp only [VersionNegotiationPBOwn, vnTail]; exact pack_ex_pure vPad hvP Entails.rfl
  set cur1 := [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
  have hvn_msg : encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn =
      cur1 ++ encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction ++
        encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams := by
    unfold encodeMessage; rw [encodeKey_1_lenDelim]
    change [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) ++
      (encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction ++
        encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams) = _
    simp only [cur1, List.append_assoc]
  let cpTag : BitVec 32 := match vn.chainParams with | none => 0#32 | some _ => 1#32
  -- B56: vn.chainParams (field 4)
  have hb56 : ∀ (curC : List (BitVec 8)),
      curC = cur1 ++ encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction ++
        encodeInt32Field 3#32 vn.minVersion →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 56
        [.i64 (cpTag.zeroExtend 64), .i64 wChain, .i64 selfPtr, .i64 wInner, .i64 outVecPtr,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curC ∗ Frame) tailPost := by
    intro curC hcurC; dsimp only [vnMem, vnTail] at hpack_vn ⊢; pq_enter
    cases hcp : vn.chainParams with
    | none =>
      rw [show cpTag = 0#32 by simp [cpTag, hcp],
        show (((0#32 : BitVec 32).zeroExtend 64).truncate 32 == 0#32) = true by decide]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [hcp] at hpack_vn; pq_sep_rw [hpack_vn]
      rw [hvn_msg, ← hcurC, hcp] at hk; simp only [encodeOptMessage, List.append_nil] at hk
      exact pq_conseq (by sep_perm) hk
    | some p =>
      rw [show cpTag = 1#32 by simp [cpTag, hcp],
        show (((1#32 : BitVec 32).zeroExtend 64).truncate 32 == 0#32) = false by decide]
      refine ⟨Bool.noConfusion, fun _ => ?_⟩
      dsimp only [OptChainParamsPBOwn]; pq_pure_left htp
      have ha1c : (selfPtr + 0x18#64) + 4#64 = selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
      have ha20 : (selfPtr + 0x18#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1c, ha20]
      have hpair := ptsToU32_pair_eq_u64 (selfPtr + 0x1c#64) dq p.maxJump p.maxOooKeys
      rw [show (selfPtr + 0x1c#64) + 4#64 = selfPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl] at hpair
      pq_sep_rw [Entails.of_eq hpair]; pq_enter; pq_steps
      pq_call_cp deps, 4#32, p, (ab 0 + 12#64), bufPtr, cap, curC
      · pq_steps; pq_sep_rw [Entails.of_eq hpair.symm]
        pq_sep_rw [show (ptsToU32 (selfPtr + 0x18#64) dq 1#32 ∗
            ptsToU32 (selfPtr + 0x1c#64) dq p.maxJump ∗ ptsToU32 (selfPtr + 0x20#64) dq p.maxOooKeys) ⊢
            OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some p) by
          dsimp only [OptChainParamsPBOwn]; rw [ha1c, ha20]; exact pure_sepConj_intro_left htp Entails.rfl]
        rw [hcp] at hpack_vn; pq_sep_rw [hpack_vn]
        rw [hvn_msg, ← hcurC, hcp] at hk; dsimp only [encodeOptMessage] at hk
        exact pq_conseq (by sep_perm) hk
      · exact ⟨by decide, by simpa using append32_trunc32 p.maxOooKeys p.maxJump,
          by simpa using append32_lsr32_trunc32 p.maxOooKeys p.maxJump,
          rfl, by decide, by decide, by
            rw [hvn_msg, ← hcurC, hcp] at hfit; dsimp only [encodeOptMessage] at hfit
            rw [List.length_append] at hfit; exact hfit⟩
  -- B53: vn.minVersion (field 3, 0x18)
  have hb53 : ∀ (curM : List (BitVec 8)),
      curM = cur1 ++ encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 53
        [.i64 (vn.minVersion.signExtend 64), .i64 (cpTag.zeroExtend 64), .i64 wChain, .i64 selfPtr,
          .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curM ∗ Frame) tailPost := by
    intro curM hcurM; dsimp only [vnMem, vnTail] at hb56 ⊢
    have hfitM : curM.length + (encodeInt32Field 3#32 vn.minVersion).length ≤ cap := by
      rw [hvn_msg, ← hcurM] at hfit; simp only [List.length_append] at hfit; omega
    pq_enter
    step_i32_field deps ab bufPtr cap hvf 3#32, 0x18#8, vn.minVersion, curM, (rw [hcurM]), hfitM, hb56
  -- B50: vn.direction (field 2, 0x10)
  have hb50 : ∀ (curD : List (BitVec 8)),
      curD = cur1 ++ encodeBytesField 1#32 vn.authKey →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 50
        [.i64 (vn.direction.signExtend 64), .i64 (vn.minVersion.signExtend 64), .i64 (cpTag.zeroExtend 64),
          .i64 wChain, .i64 selfPtr, .i64 wInner, .i64 outVecPtr,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curD ∗ Frame) tailPost := by
    intro curD hcurD; dsimp only [vnMem, vnTail] at hb53 ⊢
    have hfitD : curD.length + (encodeInt32Field 2#32 vn.direction).length ≤ cap := by
      rw [hvn_msg, ← hcurD] at hfit; simp only [List.length_append] at hfit; omega
    pq_enter
    step_i32_field deps ab bufPtr cap hvf 2#32, 0x10#8, vn.direction, curD, (rw [hcurD]), hfitD, hb53
  -- Unpack vn.authKey for B30..B49
  dsimp only [SpqrByteVecOwn]; pq_exists akCap; pq_exists akBuf; pq_pure_left hakP
  let akMem : SepProp :=
    ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
    ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
    (if akCap = 0 then emp else ptsTo akBuf dq vn.authKey ∗
      if dq = .full then ptsToUninit (akBuf + BitVec.ofNat 64 vn.authKey.length) (akCap - vn.authKey.length) ∗
        m.Block akBuf akCap else emp)
  let vnOpenMem : SepProp := ptsToUninit (ab 0) 12 ∗ akMem ∗ vnTail
  have hrep_ak : akMem ⊢ SpqrByteVecOwn m.Block selfPtr dq vn.authKey :=
    pack_byteVec (block := m.Block) (dq := dq) hakP
  -- B47: vn.authKey ≠ [] (spills cpTag @ ab 0 and outVecPtr @ ab 0 + 4)
  have hb47 : vn.authKey.length ≠ 0 →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 47
        [.i64 (cpTag.zeroExtend 64), .i64 selfPtr, .i64 outVecPtr,
          .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 (vn.direction.signExtend 64),
          .i64 (vn.minVersion.signExtend 64), .i64 wChain, .i64 wInner,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap cur1 ∗ Frame) tailPost := by
    intro hlen_nz; dsimp only [vnOpenMem, akMem, vnTail]
    have hbf := encodeBytesField_ne_zero 1#32 vn.authKey hlen_nz
    rw [encodeKey_1_lenDelim] at hbf
    have hbf_fit : cur1.length + 1 + (encodeVarint (BitVec.ofNat 64 vn.authKey.length)).length +
        vn.authKey.length ≤ cap := by
      rw [hvn_msg, hbf] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
    have hakCap_nz : akCap ≠ 0 := by omega
    have hite_v : (if akCap = 0 then emp else ptsTo akBuf dq vn.authKey ∗
        if dq = .full then ptsToUninit (akBuf + BitVec.ofNat 64 vn.authKey.length) (akCap - vn.authKey.length) ∗
          m.Block akBuf akCap else emp) =
        (ptsTo akBuf dq vn.authKey ∗
          if dq = .full then ptsToUninit (akBuf + BitVec.ofNat 64 vn.authKey.length) (akCap - vn.authKey.length) ∗
            m.Block akBuf akCap else emp) :=
      ite_eq_right (fun h => absurd h hakCap_nz)
    rw [hite_v]
    have hun12 : ptsToUninit (ab 0) 12 = (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 8) :=
      ptsToUninit_add (addr := ab 0) (m := 4) (n := 8) (by decide)
    rw [hun12]; open_vec_push bufPtr cap hvf cur1; pq_enter; pq_steps
    close_vec_byte cur1, 0x0a#8, hvf
    pq_call_var deps, (BitVec.ofNat 64 vn.authKey.length), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x0a#8])
    · set curNext := (cur1 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length)
      have hcurNext_len : curNext.length = cur1.length + 1 +
          (encodeVarint (BitVec.ofNat 64 vn.authKey.length)).length := by
        simp only [curNext, List.length_append, List.length_singleton]
      pq_sep_rw [spqrByteVecCapOwn_drop_pure cap curNext (by omega)]
      pq_sep_rw [uninit_split_at bufPtr curNext.length vn.authKey.length cap (by omega) hvf.2.2.2]
      pq_steps; rw [sub_hi_false (by omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      have hlen_bv : (BitVec.ofNat 64 vn.authKey.length).toNat = vn.authKey.length :=
        bv64_len_toNat hakP.2.1 hakP.2.2.1
      pq_sep_rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 curNext.length) vn.authKey.length ⊢
        ptsToUninit (bufPtr + BitVec.ofNat 64 curNext.length) (BitVec.ofNat 64 vn.authKey.length).toNat
        from by rw [hlen_bv]; exact Entails.rfl]
      pq_enter; pq_steps; pq_call_cpy deps, vn.authKey
      · pq_steps; pq_sep_rw [spqrByteVecCapOwn_close_slice curNext vn.authKey (by omega) hvf (by omega)]
        dsimp only [akMem] at hrep_ak; rw [hite_v] at hrep_ak; pq_sep_rw [hrep_ak]
        rw [show (cpTag.zeroExtend 64).truncate 32 = cpTag by bv_omega]
        have hrecl : (ptsToU32 (ab 0) .full cpTag ∗ ptsToU64 (ab 0 + 4#64) .full outVecPtr) ⊢
            |==> ptsToUninit (ab 0) 12 := by
          rw [hun12]
          exact Entails.trans
            (AtomSep.sepConj_mono (ptsTo_uninit_of_full (ab 0) (leBytes32 cpTag))
              (ptsTo_uninit_of_full (ab 0 + 4#64) (leBytes64 outVecPtr)))
            (AtomSep.bupd_sepConj _ _)
        refine pq_bupd (Entails.trans (by sep_perm : _ ⊢
            (ptsToU32 (ab 0) .full cpTag ∗ ptsToU64 (ab 0 + 4#64) .full outVecPtr) ∗ _)
          (Entails.trans (sepConj_mono_left _ hrecl) (AtomSep.bupd_frame_r _ _))) ?_
        exact pq_conseq (by dsimp only [vnMem, vnTail]; sep_perm)
          (hb50 (curNext ++ vn.authKey) (by simp only [curNext, hbf, List.append_assoc]))
      · exact ⟨hlen_bv.symm, bv64_dst_bound (Nat.pos_of_ne_zero hlen_nz) (by omega) hcap63 hvf.2.2.2,
          by rw [hlen_bv]; omega⟩
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
  -- B42: vn.chainParams = none -> sum rawLen, call encode_varint, branch on authKey.length
  have hb42 : vn.chainParams = none →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 42
        [.i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen), .i64 (BitVec.ofNat 64 mvLen),
          .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 (cpTag.zeroExtend 64), .i64 selfPtr,
          .i64 outVecPtr, .i64 (vn.direction.signExtend 64), .i64 (vn.minVersion.signExtend 64),
          .i64 wChain, .i64 wInner, .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hcp
    have hcp0 : cpLen = 0 := by simp [cpLen, hcp, encodeOptMessage]
    have hsum : (BitVec.ofNat 64 dirLen + BitVec.ofNat 64 akLen) + BitVec.ofNat 64 mvLen =
        BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
    pq_enter
    pq_call_var deps, (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length),
      (ab 0 + 12#64), bufPtr, cap, [0x0a#8]
    · pq_steps; pq_branch_bv hne_ak
      · exact pq_conseq (by sep_perm) (hb47 (fun h0 => by rw [h0] at hne_ak; simp at hne_ak))
      · have hz : vn.authKey.length = 0 := by
          have hbv : BitVec.ofNat 64 vn.authKey.length = 0#64 := by
            by_contra h; exact absurd (bne_iff_ne.mpr h) (by simp [hne_ak])
          have ht := congrArg BitVec.toNat hbv; rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at ht; exact ht
        pq_enter; dsimp only [vnOpenMem]; pq_sep_rw [hrep_ak]
        exact pq_conseq (by dsimp only [vnMem]; sep_perm)
          (hb50 cur1 (by rw [List.eq_nil_of_length_eq_zero hz, encodeBytesField_zero, List.append_nil]))
    · exact ⟨hsum, rfl, by rw [List.length_singleton, encodeVarint_length_eq]; omega⟩
  -- B34..B46: vn.chainParams = some p -> compute cpLen, call encode_varint, branch on authKey.length
  have hb34 : ∀ p, vn.chainParams = some p →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 34
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
          .i64 (BitVec.ofNat 64 mvLen), .i64 (BitVec.ofNat 64 vn.authKey.length),
          .i64 (vn.direction.signExtend 64), .i64 (cpTag.zeroExtend 64), .i64 outVecPtr,
          .i64 (vn.minVersion.signExtend 64), .i64 wChain, .i64 wInner,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro p hcp
    have hcp_len : cpLen = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by
      simp only [cpLen, hcp, encodeOptMessage]; exact chainParams_msg_len p
    have hb46 : ∀ (oooN jumpN : Nat), oooN + jumpN = cpLen →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 46
          [.i64 (BitVec.ofNat 64 oooN), .i64 (BitVec.ofNat 64 jumpN),
            .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
            .i64 (BitVec.ofNat 64 mvLen), .i64 (BitVec.ofNat 64 vn.authKey.length),
            .i64 (vn.direction.signExtend 64), .i64 (cpTag.zeroExtend 64), .i64 selfPtr,
            .i64 outVecPtr, .i64 (vn.minVersion.signExtend 64), .i64 wChain, .i64 wInner,
            .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
          (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
      intro oooN jumpN hcp_sum
      have hsum : (BitVec.ofNat 64 dirLen + BitVec.ofNat 64 akLen) +
          (BitVec.ofNat 64 mvLen + (BitVec.ofNat 64 oooN + BitVec.ofNat 64 jumpN)) =
          BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
      pq_enter
      pq_call_var deps, (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length),
        (ab 0 + 12#64), bufPtr, cap, [0x0a#8]
      · pq_steps; pq_branch_bv hze_ak
        · have hz : vn.authKey.length = 0 := by
            have ht := congrArg BitVec.toNat (beq_iff_eq.mp hze_ak)
            rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at ht; exact ht
          dsimp only [vnOpenMem]; pq_sep_rw [hrep_ak]
          exact pq_conseq (by dsimp only [vnMem]; sep_perm)
            (hb50 cur1 (by rw [List.eq_nil_of_length_eq_zero hz, encodeBytesField_zero, List.append_nil]))
        · exact pq_conseq (by sep_perm) (hb47 (fun h0 => by rw [h0] at hze_ak; simp at hze_ak))
      · exact ⟨hsum, rfl, by rw [List.length_singleton, encodeVarint_length_eq]; omega⟩
    have hb36 : ∀ (jumpN : Nat), jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys ≠ 0#32 →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 36
          [.i64 (p.maxOooKeys.zeroExtend 64), .i64 (BitVec.ofNat 64 jumpN),
            .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
            .i64 (BitVec.ofNat 64 mvLen), .i64 (BitVec.ofNat 64 vn.authKey.length),
            .i64 (vn.direction.signExtend 64), .i64 (cpTag.zeroExtend 64), .i64 selfPtr,
            .i64 outVecPtr, .i64 (vn.minVersion.signExtend 64), .i64 wChain, .i64 wInner,
            .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
          (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
      intro jumpN hjn hne; pq_enter; rw [hw_varint_vdec_bv, hw_u32_field_len_vdec hne]
      exact hb46 (u32VarintFieldEncodedLen p.maxOooKeys) jumpN (by omega)
    have hb45 : ∀ (jumpN : Nat), jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys = 0#32 →
        PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 45
          [.i64 (BitVec.ofNat 64 jumpN), .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
            .i64 (BitVec.ofNat 64 mvLen), .i64 (BitVec.ofNat 64 vn.authKey.length),
            .i64 (vn.direction.signExtend 64), .i64 (cpTag.zeroExtend 64), .i64 selfPtr,
            .i64 outVecPtr, .i64 (vn.minVersion.signExtend 64), .i64 wChain, .i64 wInner,
            .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
          (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
      intro jumpN hjn hz; pq_enter
      exact hb46 0 jumpN (by simp [hcp_len, hjn, u32VarintFieldEncodedLen, hz])
    dsimp only [vnOpenMem, vnTail] at hb36 hb45 ⊢
    step_cp_len_pair p hcp hb36 hb45
  -- B41 (minVersion = 0) and B33 (minVersion ≠ 0): load cpTag at +0x18 -> B34 / B42
  have hb41 : vn.minVersion = 0#32 →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 41
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
          .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 outVecPtr,
          .i64 (vn.direction.signExtend 64), .i64 (vn.minVersion.signExtend 64),
          .i64 wChain, .i64 wInner, .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hmvz
    have hmv0 : mvLen = 0 := by simp [mvLen, i32VarintFieldEncodedLen, hmvz]
    dsimp only [vnOpenMem, vnTail] at hb42 hb34 ⊢
    rw [hmv0] at hb42 hb34
    step_optCp_branch 1, 1, hb42, hb34, skip
  have hb33 : vn.minVersion ≠ 0#32 →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 33
        [.i64 (vn.minVersion.signExtend 64), .i64 selfPtr, .i64 (BitVec.ofNat 64 dirLen),
          .i64 (BitVec.ofNat 64 akLen), .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 outVecPtr,
          .i64 (vn.direction.signExtend 64), .i64 wChain, .i64 wInner,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hmvne; dsimp only [vnOpenMem, vnTail] at hb42 hb34 ⊢
    step_optCp_branch 0, 1, hb42, hb34, (rw [hw_varint_vdec_bv, hw_i32_field_len_vdec hmvne])
  -- B40 (direction = 0) and B32 (direction ≠ 0): load minVersion at +0x28 -> B33 / B41
  have hb40 : vn.direction = 0#32 →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 40
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 akLen), .i64 (BitVec.ofNat 64 vn.authKey.length),
          .i64 outVecPtr, .i64 (vn.direction.signExtend 64), .i64 wChain, .i64 wInner,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hdirz; dsimp only [vnOpenMem, vnTail] at hb33 hb41 ⊢
    have hdir0 : dirLen = 0 := by simp [dirLen, i32VarintFieldEncodedLen, hdirz]
    pq_enter; pq_steps; rw [sext32_trunc32]; pq_branch_bv hmv_ne
    · rw [hdir0] at hb33
      exact pq_conseq (by sep_perm) (hb33 (fun h => by rw [h] at hmv_ne; simp at hmv_ne))
    · rw [hdir0] at hb41
      exact pq_conseq (by sep_perm) (hb41 (by by_contra h; exact absurd (bne_iff_ne.mpr h) (by simp [hmv_ne])))
  have hb32 : vn.direction ≠ 0#32 →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 32
        [.i64 (vn.direction.signExtend 64), .i64 selfPtr, .i64 (BitVec.ofNat 64 akLen),
          .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 outVecPtr, .i64 wChain, .i64 wInner,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)]
        (vnOpenMem ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap [0x0a#8] ∗ Frame) tailPost := by
    intro hdirne; dsimp only [vnOpenMem, vnTail] at hb41 hb33 ⊢
    pq_enter; pq_steps; rw [hw_varint_vdec_bv, hw_i32_field_len_vdec hdirne, sext32_trunc32]
    pq_branch_bv hmv0
    · exact pq_conseq (by sep_perm) (hb41 (beq_iff_eq.mp hmv0))
    · exact pq_conseq (by sep_perm) (hb33 (fun h => by rw [h] at hmv0; simp at hmv0))
  -- B30: push 0x0a#8 directly to bufPtr + 0 and store len = 1 at ab 0 + 28 -> B39 / B31
  dsimp only [vnOpenMem, akMem, vnTail] at hb32 hb40 ⊢
  pq_sep_rw [spqrByteVecCapOwn_drop_pure cap [] (by omega)]
  pq_sep_rw [uninit_split_at bufPtr 0 1 cap (by omega) hvf.2.2.2]
  pq_sep_rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 0) 1 ⊢ ptsToUninit bufPtr 1 from by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact Entails.rfl]
  pq_enter; pq_steps; pq_branch_bv hak0
  · pq_sep_rw [show ptsTo bufPtr .full [0x0a#8] ⊢
        ptsTo (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) .full [0x0a#8] from by
      simp only [List.length_nil, BitVec.add_zero]; exact Entails.rfl]
    close_vec_byte [], 0x0a#8, hvf
    have hz : vn.authKey.length = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hak0)
      rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at ht; exact ht
    have hakLen0 : akLen = 0 := by simp [akLen, List.eq_nil_of_length_eq_zero hz, encodeBytesField_zero]
    pq_enter; pq_steps; rw [sext32_trunc32]; pq_branch_bv hdir_ne
    · rw [hakLen0] at hb32
      exact pq_conseq (by sep_perm) (hb32 (fun h => by rw [h] at hdir_ne; simp at hdir_ne))
    · rw [hakLen0] at hb40
      exact pq_conseq (by sep_perm) (hb40 (by by_contra h; exact absurd (bne_iff_ne.mpr h) (by simp [hdir_ne])))
  · pq_sep_rw [show ptsTo bufPtr .full [0x0a#8] ⊢
        ptsTo (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) .full [0x0a#8] from by
      simp only [List.length_nil, BitVec.add_zero]; exact Entails.rfl]
    close_vec_byte [], 0x0a#8, hvf
    have hnz : vn.authKey.length ≠ 0 := fun h0 => by rw [h0] at hak0; simp at hak0
    pq_enter; pq_steps; rw [hw_varint_vdec_bv, authKey_len_bv_eq hnz, sext32_trunc32]
    pq_branch_bv hdir0
    · exact pq_conseq (by sep_perm) (hb40 (beq_iff_eq.mp hdir0))
    · exact pq_conseq (by sep_perm) (hb32 (fun h => by rw [h] at hdir0; simp at hdir0))

/-! ## 3. `B0..B29`, `B37`: Whole-Function V2 Specification & Entry Proof -/

/-- Native ProofLib V2 `CallSpec` for `PqRatchetState::encode_to_vec` including its `.rodata`
jump-table resource. -/
@[expose] def pqRatchetEncodeToVecV2Spec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : CallSpec :=
  CallSpec.fn2_void stackNeed .sysv
    (fun x0 x1 =>
      ⌜x0 = outVecPtr ∧ x1 = selfPtr ∧
        outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ outVecPtr.toNat % 8 = 0 ∧
        selfPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
        (encodeState st).length < 2 ^ 62 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outVecPtr 24 ∗
      PqRatchetStatePBOwn block selfPtr dq st ∗
      heap physAvail slotsAvail ∗
      ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block outVecPtr .full (encodeState st) ∗
        PqRatchetStatePBOwn block selfPtr dq st ∗
        heap physAfter slotsAfter)

theorem b0_encode_to_vec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outVecPtr selfPtr : BitVec 64)
    (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail allocStackNeed physNeed slotsNeed stackNeed : Nat)
    (deps : PqEncDeps m ctx dq physAvail slotsAvail allocStackNeed)
    (hmax : (encodeState st).length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys : pqRatchetEncodePhysNeed st ≤ physNeed)
    (hslots : pqRatchetEncodeSlotsNeed st ≤ slotsNeed) :
    FnV2OkWith (VDec.IR.AllocaBaseBoundsOk pqEncIR.allocas) onExit
      (pqEncCfg pl allocStackNeed) ctx pqEncIR
      (pqRatchetEncodeToVecV2Spec pl m.Heap m.Block outVecPtr selfPtr dq st
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro ab args hab hm
  rcases hab 0 36 rfl with ⟨hab_ne, hab_bnd⟩
  dsimp only [USER_VA_LIMIT] at hab_bnd
  dsimp only [VDec.V2.ArgsMatchSig, pqRatchetEncodeToVecV2Spec,
    CallSpec.fn2_void, AtomSep.ABI.V2.CallSig.c, AtomSep.ABI.V2.CallSig.argLocs] at hm
  rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]] at hm
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  · exact False.elim hm
  · cases a0 <;> simp [VDec.V2.ArgsMatchLocs, AtomSep.ABI.V2.RegLoc.matchesVal] at hm
  swap
  · cases a0 <;> cases a1 <;> simp [VDec.V2.ArgsMatchLocs, AtomSep.ABI.V2.RegLoc.matchesVal] at hm
  cases a0 with | i64 x0 => _ | _ => simp [VDec.V2.ArgsMatchLocs, AtomSep.ABI.V2.RegLoc.matchesVal] at hm
  cases a1 with | i64 x1 => _ | _ => simp [VDec.V2.ArgsMatchLocs, AtomSep.ABI.V2.RegLoc.matchesVal] at hm
  clear hm
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm ctx _))
    (Entails.trans (sepConj_mono_left ctx ?_) (AtomSep.sepImp_mp _ _))
  dsimp only [pqRatchetEncodeToVecV2Spec, CallSpec.fn2_void, abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64, PqRatchetStatePBOwn]
  pq_pure_left hpre
  rcases hpre with ⟨hx0, hx1, hout_bnd, hout_al, hself_bnd, hself_al, hlen_lt, hphys_av, hslots_av⟩
  subst x0 x1
  have hab12_bnd : (ab 0 + 12#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  set vnMsgLen := (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length
  set chMsgLen := (encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length
  set v1MsgLen := (match st.inner with
    | none => ([] : List (BitVec 8))
    | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v).length
  set totalLen := (encodeState st).length
  have htot_eq : totalLen = vnMsgLen + chMsgLen + v1MsgLen := by
    dsimp only [totalLen, vnMsgLen, chMsgLen, v1MsgLen]
    rw [encodeState_eq, List.length_append, List.length_append]
    cases st.inner with | none => rfl | some i => cases i; rfl
  let goalTP : List Val → SepProp := fun rv =>
    (pqRatchetEncodeToVecV2Spec pl m.Heap m.Block outVecPtr selfPtr dq st
      physAvail slotsAvail physNeed slotsNeed stackNeed).post
      (abiValsOfVals [.i64 outVecPtr, .i64 selfPtr]) (abiValsOfVals rv)
  let goalPost : List Val → SepProp := fun rv => goalTP rv ∗ allocasUninit ab [36] 0
  change PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab
    goalPost 0 [.i64 outVecPtr, .i64 selfPtr] _ goalTP
  have halloc36 : allocasUninit ab pqEncIR.allocas 0 ⊢
      (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 16 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗ emp) := by
    change allocasUninit ab [36] 0 ⊢ _; dsimp only [allocasUninit]
    have h1 := ptsToUninit_add (addr := ab 0) (m := 12) (n := 24) (by decide)
    have h2 : ptsToUninit (ab 0 + 12#64) 24 =
        (ptsToUninit (ab 0 + 12#64) 16 ∗ ptsToUninit (ab 0 + 28#64) 8) := by
      rw [show ab 0 + 28#64 = (ab 0 + 12#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsToUninit_add (addr := ab 0 + 12#64) (m := 16) (n := 8) (by decide)
    rw [h1, h2]; exact by sep_perm
  pq_sep_rw [halloc36]
  let stAlloc : SepProp :=
    ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 16 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗ emp ∗
    ptsToUninit outVecPtr 24
  let stRest : SepProp :=
    OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
    OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner ∗
    m.Heap physAvail slotsAvail ∗
    ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes
  let stMem : SepProp := stAlloc ∗ OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗ stRest
  -- Helper: from B58 through B84 to B87 and postcondition
  have htail : ∀ (bufPtr wChain wInner : BitVec 64) (physAfter slotsAfter : Nat)
      (hvf : VecCapFacts (ab 0 + 12#64) bufPtr totalLen)
      (hwCh : ConditionHolds .EQ (addPState wChain 1#64) = st.chain.isNone)
      (hwIn : match st.inner with | none => wInner = nicheMinus3Word | some (.v1 v) => V1Word0Spec v wInner)
      (hpA : physAvail - physNeed ≤ physAfter) (hsA : slotsAvail - slotsNeed ≤ slotsAfter),
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 58
        [.i64 wChain, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x30#64),
          .i64 selfPtr, .i64 (selfPtr + 0x80#64)]
        (ptsToUninit (ab 0) 12 ∗ ptsToUninit outVecPtr 24 ∗
          OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr totalLen
            (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
          (if totalLen = 0 then emp else m.Block bufPtr totalLen) ∗
          m.Heap physAfter slotsAfter) goalTP := by
    intro bufPtr wChain wInner physAfter slotsAfter hvf hwCh hwIn hpA hsA
    have hb87 : PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 87 [.i64 outVecPtr]
        (ptsToUninit (ab 0) 12 ∗ SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr totalLen (encodeState st) ∗
          ptsToUninit outVecPtr 24 ∗
          OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
          OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
          (if totalLen = 0 then emp else m.Block bufPtr totalLen) ∗
          m.Heap physAfter slotsAfter) goalTP := by
      refine b87_epilogue_ok (outVecPtr := outVecPtr) (bufPtr := bufPtr) (cap := totalLen)
        (fullBs := encodeState st) rfl hout_bnd ?_
      dsimp only [goalTP, pqRatchetEncodeToVecV2Spec, CallSpec.fn2_void, PqRatchetStatePBOwn]
      have hvec : (SpqrByteVecCapOwn outVecPtr bufPtr totalLen (encodeState st) ∗
          (if totalLen = 0 then emp else m.Block bufPtr totalLen)) ⊢
          SpqrByteVecOwn m.Block outVecPtr .full (encodeState st) := by
        by_cases ht0 : totalLen = 0
        · simp only [ht0, ↓reduceIte, List.eq_nil_of_length_eq_zero ht0]
          exact Entails.trans (by sep_perm) (spqrByteVecCapOwn_zero_to_own m.Block outVecPtr bufPtr)
        · simp only [ht0, ↓reduceIte]
          exact spqrByteVecCapOwn_pos_to_own m.Block outVecPtr bufPtr totalLen (encodeState st)
            (Nat.pos_of_ne_zero ht0)
      let postBody (pa' sa' : Nat) : SepProp :=
        ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
        SpqrByteVecOwn m.Block outVecPtr .full (encodeState st) ∗
        (⌜selfPtr.toNat + 0x160 ≤ 2 ^ 64⌝ ∗
          OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner) ∗
        m.Heap pa' sa'
      change _ ⊢ ∃ₛ pa', ∃ₛ sa', postBody pa' sa'
      refine Entails.trans ?_ (Entails.trans (sepExists_intro (postBody physAfter) slotsAfter)
        (sepExists_intro (fun pa' => ∃ₛ sa', postBody pa' sa') physAfter))
      refine pure_sepConj_intro_left ⟨hpA, hsA⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢
          (SpqrByteVecCapOwn outVecPtr bufPtr totalLen (encodeState st) ∗
            (if totalLen = 0 then emp else m.Block bufPtr totalLen)) ∗
          (OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
            OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
            OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner) ∗
          m.Heap physAfter slotsAfter ∗
          ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes) ?_
      refine Entails.trans (sepConj_mono_left _ hvec) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left hself_bnd Entails.rfl))) ?_
      exact Entails.trans (by sep_perm : _ ⊢
          (SpqrByteVecOwn m.Block outVecPtr .full (encodeState st) ∗ _ ∗ m.Heap physAfter slotsAfter) ∗ _)
        (sepConj_elim_left _ _)
    refine pq_conseq (by sep_perm)
      (b58_chain_ok deps
        (curBs := encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation)
        st.chain hvf hwCh (by omega) ?_)
    refine pq_conseq (by sep_perm)
      (b84_v1_ok deps
        (curBs := encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
          encodeOptMessage ChainPB.encodeRaw 2#32 st.chain)
        st.inner hvf hwIn (by rw [List.length_append]; change vnMsgLen + chMsgLen + v1MsgLen ≤ totalLen; omega) ?_)
    cases hin : st.inner with
    | none =>
      rw [hin] at hb87; have h1 := encodeState_eq st; rw [hin] at h1; rw [← h1]
      exact pq_conseq (by sep_perm) hb87
    | some i =>
      cases i with | v1 v =>
      rw [hin] at hb87; have h1 := encodeState_eq st; rw [hin] at h1; rw [← h1]
      exact pq_conseq (by sep_perm) hb87
  -- B23: add v1MsgLen + (vnMsgLen + chMsgLen) = totalLen -> B24 -> B27 -> B37 | B28 -> B29 -> B58/B30
  have hb23 : ∀ (wVn wChain wInner : BitVec 64),
      ConditionHolds .EQ (addPState wVn 1#64) = st.versionNegotiation.isNone →
      ConditionHolds .EQ (addPState wChain 1#64) = st.chain.isNone →
      (match st.inner with | none => wInner = nicheMinus3Word | some (.v1 v) => V1Word0Spec v wInner) →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 23
        [.i64 (BitVec.ofNat 64 v1MsgLen), .i64 (BitVec.ofNat 64 (vnMsgLen + chMsgLen)),
          .i64 wVn, .i64 wChain, .i64 selfPtr, .i64 wInner, .i64 outVecPtr,
          .i64 (selfPtr + 0x30#64), .i64 (selfPtr + 0x80#64)] stMem goalTP := by
    intro wVn wChain wInner hwVn hwCh hwIn; dsimp only [stMem, stAlloc, stRest]
    pq_enter; rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [show BitVec.ofNat 64 v1MsgLen + BitVec.ofNat 64 (vnMsgLen + chMsgLen) =
      BitVec.ofNat 64 totalLen by rw [← BitVec.ofNat_add]; congr 1; omega]
    pq_enter; rw [bit63_ofNat_lt62 hlen_lt]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    pq_enter; pq_branch_bv htot0
    · have hz : totalLen = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp htot0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      have ⟨hvn0, _, _, _⟩ := encodeState_len_zero st hz
      pq_enter; pq_steps; rw [hwVn, hvn0]; dsimp only [Option.isNone]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [show (1#32 : BitVec 32).zeroExtend 64 = 1#64 by decide]
      have hvf0 : VecCapFacts (ab 0 + 12#64) 1#64 totalLen := by
        rw [hz]; exact ⟨hab12_bnd, by omega, by decide, by decide⟩
      have hpack0 : (ptsToU64 (ab 0 + 12#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 12#64 + 8#64) .full 1#64 ∗ ptsToU64 (ab 0 + 28#64) .full 0#64) ⊢
          SpqrByteVecCapOwn (ab 0 + 12#64) 1#64 totalLen [] := by
        have h := pack_vecCap_empty hvf0
        rw [show (ab 0 + 12#64) + 16#64 = ab 0 + 28#64 by rw [BitVec.add_assoc]; rfl] at h
        rw [hz] at h ⊢; simp only [↓reduceIte] at h; exact Entails.trans (by sep_perm) h
      pq_sep_rw [hpack0]
      have hht := htail 1#64 wChain wInner physAvail slotsAvail hvf0 hwCh hwIn (by omega) (by omega)
      rw [hvn0, hz] at hht; simp only [encodeOptMessage, ↓reduceIte] at hht; rw [hz]
      exact pq_conseq (by sep_perm) hht
    · have hnz : totalLen ≠ 0 := fun h => by rw [h] at htot0; simp at htot0
      have htot_toNat : (BitVec.ofNat 64 totalLen).toNat = totalLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpneed : pqRatchetEncodePhysNeed st = mallocPhysCost totalLen := by
        unfold pqRatchetEncodePhysNeed; simp [totalLen, hnz]
      have hsneed : pqRatchetEncodeSlotsNeed st = mallocSlotsCost totalLen := by
        unfold pqRatchetEncodeSlotsNeed; simp [totalLen, hnz]
      have hpcost : mallocPhysCost totalLen ≤ physAvail := by omega
      have hscost : mallocSlotsCost totalLen ≤ slotsAvail := by omega
      pq_enter; refine pq_call_shim deps ?_; pq_steps
      pq_call_alc deps, r0
      · pq_pure_left halloc_p; pq_steps
        rcases halloc_p with ⟨hbne, _, _, hbbnd⟩
        rw [htot_toNat] at hbbnd ⊢; rw [beq_eq_false_iff_ne.mpr hbne]
        refine ⟨Bool.noConfusion, fun _ => ?_⟩
        pq_enter; pq_steps
        have hvf : VecCapFacts (ab 0 + 12#64) r0 totalLen := ⟨hab12_bnd, by omega, hbne, hbbnd⟩
        have hpack_c : (ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 totalLen) ∗
            ptsToU64 (ab 0 + 12#64 + 8#64) .full r0 ∗ ptsToU64 (ab 0 + 28#64) .full 0#64 ∗
            ptsToUninit r0 totalLen) ⊢ SpqrByteVecCapOwn (ab 0 + 12#64) r0 totalLen [] := by
          have h := pack_vecCap_empty hvf
          rw [show (ab 0 + 12#64) + 16#64 = ab 0 + 28#64 by rw [BitVec.add_assoc]; rfl] at h
          simp only [hnz, ↓reduceIte] at h; exact Entails.trans (by sep_perm) h
        have hht := htail r0 wChain wInner (physAvail - mallocPhysCost totalLen)
          (slotsAvail - mallocSlotsCost totalLen) hvf hwCh hwIn (by omega) (by omega)
        simp only [hnz, ↓reduceIte] at hht; rw [hwVn]
        cases hvn : st.versionNegotiation with
        | none =>
          dsimp only [Option.isNone]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          pq_sep_rw [hpack_c]; rw [hvn] at hht; simp only [encodeOptMessage] at hht
          exact pq_conseq (by sep_perm) hht
        | some vn =>
          dsimp only [Option.isNone]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          pq_sep_rw [hpack_c]; rw [hvn] at hht
          dsimp only [OptVersionNegotiationPBOwn, encodeOptMessage] at hht ⊢
          have hfit_vn : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ totalLen := by
            have : vnMsgLen = (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length := by
              simp [vnMsgLen, hvn, encodeOptMessage]
            omega
          exact pq_conseq (by sep_perm)
            (b30_vn_encode_ok deps vn hvf hfit_vn (pq_conseq (by sep_perm) hht))
      · simp only [htot_toNat, show ((1#32 : BitVec 32).zeroExtend 64).toNat = 1 by decide]
        exact ⟨by omega, req_le_max_of_phys_avail hpcost hmax, by decide, by omega, hpcost, hscost⟩
  -- B19: add chMsgLen + vnMsgLen -> B20 (peek inner) -> B21 | B22 -> B23
  have hb19 : ∀ (wVn wChain : BitVec 64),
      ConditionHolds .EQ (addPState wVn 1#64) = st.versionNegotiation.isNone →
      ConditionHolds .EQ (addPState wChain 1#64) = st.chain.isNone →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 19
        [.i64 (BitVec.ofNat 64 chMsgLen), .i64 (BitVec.ofNat 64 vnMsgLen),
          .i64 selfPtr, .i64 wVn, .i64 wChain, .i64 outVecPtr, .i64 (selfPtr + 0x30#64)]
        stMem goalTP := by
    intro wVn wChain hwVn hwCh; dsimp only [stMem, stAlloc, stRest] at hb23 ⊢
    pq_enter; rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [show BitVec.ofNat 64 chMsgLen + BitVec.ofNat 64 vnMsgLen =
      BitVec.ofNat 64 (vnMsgLen + chMsgLen) by rw [← BitVec.ofNat_add]; congr 1; omega]
    refine wp_peek_optInner (block := m.Block) (selfPtr + 0x80#64) dq st.inner (by sep_perm)
      fun wInner _ hwIn hne3 hiRep => ?_
    pq_enter; pq_steps; rw [hne3]
    cases hin : st.inner with
    | none =>
      dsimp only [Option.isSome]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [hin] at hiRep; pq_sep_rw [hiRep]; pq_enter
      have hv1z : v1MsgLen = 0 := by simp [v1MsgLen, hin]
      have h23 := hb23 wVn wChain wInner hwVn hwCh (by rw [hin]; rw [hin] at hwIn; exact hwIn)
      rw [hv1z, hin] at h23; exact pq_conseq (by sep_perm) h23
    | some inner =>
      cases inner with | v1 v =>
      dsimp only [Option.isSome]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [hin] at hiRep hwIn; pq_sep_rw [hiRep]; dsimp only [OptPqRatchetInnerPBOwn]; pq_enter
      pq_call_enc (deps.fnSpec_encLen_18 (selfPtr + 0x80#64) v)
      · pq_steps; dsimp only [V1State.encodedLen]
        have hv1_m := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
        have hv1_eq : v1MsgLen = (encodeMessage V1State.encodeRaw 3#32 v).length := by simp [v1MsgLen, hin]
        rw [hw_varint_vdec_bv, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        rw [show BitVec.ofNat 64 (V1State.encodeRaw v).length +
            BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (V1State.encodeRaw v).length)) + 1#64 =
            BitVec.ofNat 64 v1MsgLen by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
        have h23 := hb23 wVn wChain wInner hwVn hwCh (by rw [hin]; exact hwIn)
        rw [hin] at h23; dsimp only [OptPqRatchetInnerPBOwn] at h23
        exact pq_conseq (by sep_perm) h23
      · exact ⟨rfl, by
          dsimp only [V1State.encodedLen]
          have hv1_m := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
          have hv1_eq : v1MsgLen = (encodeMessage V1State.encodeRaw 3#32 v).length := by simp [v1MsgLen, hin]
          omega⟩
  -- B10 (chain = none) and B18 (chain = some ch) -> B19
  have hb10 : ∀ (wVn wChain : BitVec 64),
      ConditionHolds .EQ (addPState wVn 1#64) = st.versionNegotiation.isNone →
      st.chain = none → ConditionHolds .EQ (addPState wChain 1#64) = true →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 10
        [.i64 (BitVec.ofNat 64 vnMsgLen), .i64 selfPtr, .i64 wVn, .i64 wChain,
          .i64 outVecPtr, .i64 (selfPtr + 0x30#64)] stMem goalTP := by
    intro wVn wChain hwVn hch0 hwCh; pq_enter
    have hchz : chMsgLen = 0 := by simp [chMsgLen, hch0, encodeOptMessage]
    have h19 := hb19 wVn wChain hwVn (by rw [hch0]; exact hwCh)
    rw [hchz] at h19; exact pq_conseq (by sep_perm) h19
  have hb18 : ∀ (wVn wChain : BitVec 64) (ch : ChainPB),
      ConditionHolds .EQ (addPState wVn 1#64) = st.versionNegotiation.isNone →
      st.chain = some ch → ConditionHolds .EQ (addPState wChain 1#64) = false →
      PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 18
        [.i64 (selfPtr + 0x30#64), .i64 (BitVec.ofNat 64 vnMsgLen), .i64 selfPtr,
          .i64 wVn, .i64 wChain, .i64 outVecPtr] stMem goalTP := by
    intro wVn wChain ch hwVn hch hwCh; dsimp only [stMem, stAlloc, stRest] at hb19 ⊢
    rw [hch]; dsimp only [OptChainPBOwn]; pq_enter
    pq_call_enc (deps.fnSpec_encLen_19 (selfPtr + 0x30#64) ch)
    · pq_steps; dsimp only [ChainPB.encodedLen]
      have hch_m := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
      have hch_eq : chMsgLen = (encodeMessage ChainPB.encodeRaw 2#32 ch).length := by
        simp [chMsgLen, hch, encodeOptMessage]
      rw [hw_varint_vdec_bv, ls_msg_wrap (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [show BitVec.ofNat 64 (ChainPB.encodeRaw ch).length +
          BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (ChainPB.encodeRaw ch).length)) + 1#64 =
          BitVec.ofNat 64 chMsgLen by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
      have h19 := hb19 wVn wChain hwVn (by rw [hch]; exact hwCh)
      rw [hch] at h19; dsimp only [OptChainPBOwn] at h19
      exact pq_conseq (by sep_perm) h19
    · exact ⟨rfl, by
        dsimp only [ChainPB.encodedLen]
        have hch_m := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
        have hch_eq : chMsgLen = (encodeMessage ChainPB.encodeRaw 2#32 ch).length := by
          simp [chMsgLen, hch, encodeOptMessage]
        omega⟩
  -- B0: peek st.versionNegotiation at selfPtr -> B9 (none) | B1..B17 (some vn)
  refine wp_peek_optVn (block := m.Block) selfPtr dq st.versionNegotiation (by sep_perm)
    fun wVn _ hwVn hvnRep => ?_
  pq_enter; pq_steps; rw [hwVn]
  cases hvn : st.versionNegotiation with
  | none =>
    dsimp only [Option.isNone]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    rw [hvn] at hvnRep; pq_sep_rw [hvnRep]
    have hvnz : vnMsgLen = 0 := by simp [vnMsgLen, hvn, encodeOptMessage]
    refine wp_peek_optChain (block := m.Block) (selfPtr + 0x30#64) dq st.chain (by sep_perm)
      fun wChain _ hwChEq hwChNe hchRep => ?_
    pq_enter; pq_steps; rw [hwChNe]
    cases hch : st.chain with
    | none =>
      dsimp only [Option.isSome]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [hch] at hchRep; pq_sep_rw [hchRep]
      have h10 := hb10 wVn wChain hwVn hch (by rw [hch] at hwChEq; exact hwChEq)
      dsimp only [stMem, stAlloc, stRest] at h10; rw [hvnz, hvn, hch] at h10
      exact pq_conseq (by sep_perm) h10
    | some ch =>
      dsimp only [Option.isSome]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [hch] at hchRep; pq_sep_rw [hchRep]
      have h18 := hb18 wVn wChain ch hwVn hch (by rw [hch] at hwChEq; exact hwChEq)
      dsimp only [stMem, stAlloc, stRest] at h18; rw [hvnz, hvn, hch] at h18
      exact pq_conseq (by sep_perm) h18
  | some vn =>
    dsimp only [Option.isNone]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [hvn] at hvnRep; pq_sep_rw [hvnRep]
    have hvn_mlen := encodeMessage_length VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
    have hvn_eq : vnMsgLen = (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length := by
      simp [vnMsgLen, hvn, encodeOptMessage]
    set akLen := (encodeBytesField 1#32 vn.authKey).length
    set dirLen := i32VarintFieldEncodedLen vn.direction
    set mvLen := i32VarintFieldEncodedLen vn.minVersion
    set cpLen := (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length
    have hraw_len : (VersionNegotiationPB.encodeRaw vn).length = akLen + dirLen + mvLen + cpLen :=
      vn_encodeRaw_len vn
    rw [hvn] at hwVn; dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    pq_exists vPad; pq_pure_left hvP
    let vnBody : SepProp := SpqrByteVecOwn m.Block selfPtr dq vn.authKey ∗
      OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
      ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗ ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗
      ptsTo (selfPtr + 0x2c#64) dq vPad
    let stVnMem : SepProp := stAlloc ∗ vnBody ∗ stRest
    have hpack_vn : vnBody ⊢ OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation := by
      rw [hvn]; dsimp only [vnBody, OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
      exact pack_ex_pure vPad hvP Entails.rfl
    -- B17: sum rawLen, wrap into vnMsgLen, peek st.chain -> B10 | B18
    have hb17 : PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 17
        [.i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
          .i64 (BitVec.ofNat 64 mvLen), .i64 (BitVec.ofNat 64 cpLen),
          .i64 selfPtr, .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
      dsimp only [stVnMem, stAlloc, stRest]; pq_sep_rw [hpack_vn]
      refine wp_peek_optChain (block := m.Block) (selfPtr + 0x30#64) dq st.chain (by sep_perm)
        fun wChain _ hwChEq _ hchRep => ?_
      pq_enter; pq_steps
      have hraw_bv : (BitVec.ofNat 64 dirLen + BitVec.ofNat 64 akLen) +
          (BitVec.ofNat 64 mvLen + BitVec.ofNat 64 cpLen) =
          BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
      have hwrap_bv : BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length +
          BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)) + 1#64 =
          BitVec.ofNat 64 vnMsgLen := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
      rw [hraw_bv, hw_varint_vdec_bv, hwrap_bv, hwChEq]
      cases hch : st.chain with
      | none =>
        dsimp only [Option.isNone]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        rw [hch] at hchRep; pq_sep_rw [hchRep]
        have h10 := hb10 wVn wChain (by rw [hvn]; exact hwVn) hch (by rw [hch] at hwChEq; exact hwChEq)
        dsimp only [stMem, stAlloc, stRest] at h10; rw [hch] at h10
        exact pq_conseq (by sep_perm) h10
      | some ch =>
        dsimp only [Option.isNone]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        rw [hch] at hchRep; pq_sep_rw [hchRep]
        have h18 := hb18 wVn wChain ch (by rw [hvn]; exact hwVn) hch (by rw [hch] at hwChEq; exact hwChEq)
        dsimp only [stMem, stAlloc, stRest] at h18; rw [hch] at h18
        exact pq_conseq (by sep_perm) h18
    -- B13 (cp = none) and B6 (cp = some p) -> B17
    have hb13 : vn.chainParams = none →
        PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 13
          [.i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
            .i64 (BitVec.ofNat 64 mvLen), .i64 selfPtr, .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
      intro hcp; have hcp0 : cpLen = 0 := by simp [cpLen, hcp, encodeOptMessage]
      pq_enter; rw [hcp0] at hb17; exact hb17
    have hb6 : ∀ p, vn.chainParams = some p →
        PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 6
          [.i64 selfPtr, .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
            .i64 (BitVec.ofNat 64 mvLen), .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
      intro p hcp
      have hcp_len : cpLen = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by
        simp only [cpLen, hcp, encodeOptMessage]; exact chainParams_msg_len p
      have hb16 : ∀ (oooN jumpN : Nat), oooN + jumpN = cpLen →
          PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 16
            [.i64 (BitVec.ofNat 64 oooN), .i64 (BitVec.ofNat 64 jumpN),
              .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
              .i64 (BitVec.ofNat 64 mvLen), .i64 selfPtr, .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
        intro oooN jumpN hs; pq_enter
        rw [show BitVec.ofNat 64 oooN + BitVec.ofNat 64 jumpN = BitVec.ofNat 64 cpLen by
          rw [← BitVec.ofNat_add]; congr 1]
        exact hb17
      have hb8 : ∀ (jumpN : Nat), jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys ≠ 0#32 →
          PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 8
            [.i64 (p.maxOooKeys.zeroExtend 64), .i64 (BitVec.ofNat 64 jumpN),
              .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
              .i64 (BitVec.ofNat 64 mvLen), .i64 selfPtr, .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
        intro jumpN hjn hne; pq_enter; rw [hw_varint_vdec_bv, hw_u32_field_len_vdec hne]
        exact hb16 (u32VarintFieldEncodedLen p.maxOooKeys) jumpN (by omega)
      have hb15 : ∀ (jumpN : Nat), jumpN = 2 + u32VarintFieldEncodedLen p.maxJump → p.maxOooKeys = 0#32 →
          PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 15
            [.i64 (BitVec.ofNat 64 jumpN), .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
              .i64 (BitVec.ofNat 64 mvLen), .i64 selfPtr, .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
        intro jumpN hjn hz; pq_enter; exact hb16 0 jumpN (by simp [hcp_len, hjn, u32VarintFieldEncodedLen, hz])
      dsimp only [stVnMem, vnBody] at hb8 hb15 ⊢
      step_cp_len_pair p hcp hb8 hb15
    -- B12 (mv = 0) and B5 (mv ≠ 0) -> B6 | B13
    have hb12 : vn.minVersion = 0#32 →
        PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 12
          [.i64 selfPtr, .i64 (BitVec.ofNat 64 dirLen), .i64 (BitVec.ofNat 64 akLen),
            .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
      intro hmvz; have hmv0 : mvLen = 0 := by simp [mvLen, i32VarintFieldEncodedLen, hmvz]
      dsimp only [stVnMem, vnBody] at hb13 hb6 ⊢; rw [hmv0] at hb13 hb6
      step_optCp_branch 1, 0, hb13, hb6, skip
    have hb5 : vn.minVersion ≠ 0#32 →
        PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 5
          [.i64 (vn.minVersion.signExtend 64), .i64 selfPtr, .i64 (BitVec.ofNat 64 dirLen),
            .i64 (BitVec.ofNat 64 akLen), .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
      intro hmvne; dsimp only [stVnMem, vnBody] at hb13 hb6 ⊢
      step_optCp_branch 0, 0, hb13, hb6, (rw [hw_varint_vdec_bv, hw_i32_field_len_vdec hmvne])
    -- B3: load direction -> B11 | B4 -> B12 | B5
    have hb3 : PqEncWP (onExit := onExit) (pl := pl) ctx allocStackNeed ab goalPost 3
        [.i64 selfPtr, .i64 (BitVec.ofNat 64 akLen), .i64 wVn, .i64 outVecPtr] stVnMem goalTP := by
      dsimp only [stVnMem, vnBody] at hb12 hb5 ⊢
      pq_enter; pq_steps; rw [sext32_trunc32]; pq_branch_bv hdir0
      · have hdl0 : dirLen = 0 := by simp [dirLen, i32VarintFieldEncodedLen, beq_iff_eq.mp hdir0]
        pq_enter; pq_steps; rw [sext32_trunc32]; pq_branch_bv hmv_ne
        · rw [hdl0] at hb5
          exact pq_conseq (by sep_perm) (hb5 (fun h => by rw [h] at hmv_ne; simp at hmv_ne))
        · rw [hdl0] at hb12
          exact pq_conseq (by sep_perm) (hb12 (by by_contra h; exact absurd (bne_iff_ne.mpr h) (by simp [hmv_ne])))
      · pq_enter; pq_steps
        rw [hw_varint_vdec_bv, hw_i32_field_len_vdec (fun h => by rw [h] at hdir0; simp at hdir0), sext32_trunc32]
        pq_branch_bv hmv0
        · exact pq_conseq (by sep_perm) (hb12 (beq_iff_eq.mp hmv0))
        · exact pq_conseq (by sep_perm) (hb5 (fun h => by rw [h] at hmv0; simp at hmv0))
    -- B1: unpack vn.authKey, load len at +0x10 -> B3 (len = 0) | B2 -> B3 (len ≠ 0)
    dsimp only [SpqrByteVecOwn]; pq_exists akCap; pq_exists akBuf; pq_pure_left hakP
    have hrep_ak := pack_byteVec (block := m.Block) (dq := dq) hakP
    pq_enter; pq_steps; pq_branch_bv hak0
    · pq_sep_rw [hrep_ak]
      have hz : vn.authKey.length = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hak0)
        rw [bv64_len_toNat hakP.2.1 hakP.2.2.1] at ht; exact ht
      have hakLen0 : akLen = 0 := by simp [akLen, List.eq_nil_of_length_eq_zero hz, encodeBytesField_zero]
      rw [hakLen0] at hb3; rw [hz]
      exact pq_conseq (by dsimp only [stVnMem, stAlloc, vnBody, stRest]; sep_perm) hb3
    · pq_sep_rw [hrep_ak]
      have hnz : vn.authKey.length ≠ 0 := fun h => by rw [h] at hak0; simp at hak0
      pq_enter; rw [hw_varint_vdec_bv, authKey_len_bv_eq hnz]
      exact pq_conseq (by dsimp only [stVnMem, stAlloc, vnBody, stRest]; sep_perm) hb3

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecEntry
