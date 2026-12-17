/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.NoCollision -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue

/-!
# Shared Real-Primitive `SafeMemoReal` & `SafeAndBytes` Non-Collision Kit

Consolidates the duplicated real-primitive memo-safety and `SafeAndBytes` combinator machinery
shared across `NaturalRealCommon.RecvNoCollision23209Real`,
`SyntheticSkippedKeyReplay.RealStep2`, `SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag`,
and `SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0`:

1. Generic `MemoOKP` Comparse serialization closure (`memoP_lit_short`, `memoP_bool_serialize`,
   `memoP_slowNat_serialize`, `memoP_slowString_party`, `memoP_uint32_serialize`,
   `memo_concat_cases_real`, `memoP_concatPrefixes_suffix`, `slowNat_pos_split`,
   `memoP_recvTail`, `memoP_trState_of_dr`, `memoP_symDec`).
2. `SafeEntryReal`, `SafeMemoReal`, `masterCandOk` (all-pairs) & `masterCandOkTrie` (trie), and
   `not_memoCollisionOn_of_safeMemoReal` / `not_memoCollisionOn_of_safeMemoReal_trie`.
3. Parameterized `SafeAndBytes` combinators (`sab_congr_bs`, `sab_congr_term`, `sab_node_ai`,
   `sab_opaque`, `sab_rand`, `sab_lit_short`, `sab_lit`, `sab_litOf`, `sab_concat`,
   `sab_concatPrefixes`, `sab_dhPk`, `sab_agree`, `sab_kdf`, `sab_symEnc`, `sab_trunc8`,
   `sab_trWire`, `sab_kemPk`, `sab_kemEncap`, `sab_kemEncap_bounded`, `sab_spqrInit`,
   `sab_spqrChainKey`, `sab_spqrSendState`, `sab_spqrSendKey`, `sab_spqrSendMsg`,
   `sab_spqrSendState_direct`, `sab_spqrSendMsg_direct`, `sab_spqrRecvState`,
   `gamma_spqrRecvKey_of_sab`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit

unseal DY.Bytes
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (RecvChain TRSignalMsg TRState computeMac litByte trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup TrialCtx VisEntry
   assumedInjective concretizeAll concretizeSpqrSendMsg concretizeSpqrSendState gamma gamma'
   litOf node ofByteArray opaqueNode plaintextTerms prefixTerms randTerm spqrKeyBytes trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_litOf
   gamma'_literalToBytes gamma'_randTerm_nz gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8
   gamma_agree_dhPk_real gamma_concat gamma_dhPk_real gamma_litOf_eq gamma_randTerm_nz
   hmacSha256Fast x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel kyber1024EncapsBounded)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered assumedInjective_lit assumedInjective_litOf assumedInjective_trWireMsg
   candPairSafe candPairSafe_sound gamma_litByte_eq gamma_literalToBytes_eq noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrRecvKey_real
   gamma'_spqrRecvState_real gamma'_spqrSendKey_real gamma'_spqrSendMsg_real
   gamma'_spqrSendState_real spqrChainKeyFast spqrInitFast spqrRecvFuelOk spqrRecvKeyFast
   spqrRecvStateFast spqrSendFuelOk spqrSendKeyFast spqrSendMsgFast spqrSendStateFast)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq alice_utf8_sizes bob_utf8_sizes bool_serialize_singleton concatPrefixes_append_eq
   concatPrefixes_cons concatPrefixes_nil slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq uint32_serialize_singleton x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList
   withForcedList_eq)

/-! ## 1. Generic `MemoOKP` & Comparse Serialization Closure -/

@[expose] def MemoOKP (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (P : DY.Bytes × DY.Bytes × HwBytes → Prop) (b : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g b).memo, P x

private theorem bool_serialize_eq (b : Bool) :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b =
      [DY.Literal.literalToBytes (if b then ⟨#[1]⟩ else ⟨#[0]⟩)] := by
  obtain ⟨_, _, rfl, hser⟩ := bool_serialize_singleton_head b
  exact hser

theorem slowNat_pos_split :
    ∀ k : Nat,
      ∃ mid : List DY.Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize (k + 1) =
          mid ++ [litByte 1, litByte 0]
  | 0 => ⟨[], by
      rw [slowNat_serialize_succ, slowNat_serialize_zero,
        bool_serialize_eq true, bool_serialize_eq false]; rfl⟩
  | k + 1 => by
    obtain ⟨mid, hmid⟩ := slowNat_pos_split k
    refine ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true ++ mid, ?_⟩
    rw [slowNat_serialize_succ, hmid, List.append_assoc]

theorem memo_concat_cases_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a b : DY.Bytes}
    {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Concat.concat a b)).memo) :
    (x.1 = DY.Concat.concat a b ∧
      x.2.2 = (gamma' interp S g (DY.Concat.concat a b)).bytes) ∨
    x ∈ (gamma' interp S g a).memo ∨ x ∈ (gamma' interp S g b).memo := by
  rw [gamma'_concat] at hx ⊢
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx ⊢
  rcases hx with rfl | ha | hb
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr hb)

theorem memoP_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x)
    {ba : ByteArray} (h : ba.size < 8) :
    MemoOKP interp S g P (DY.Literal.literalToBytes ba) := by
  intro x hx
  rw [gamma'_literalToBytes] at hx
  dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  refine hShort _ (assumedInjective_lit ba) ?_
  change (ofByteArray ba).length < 8
  unfold ofByteArray; rw [List.length_map, Array.length_toList]; exact h

theorem memoP_bool_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x)
    (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b,
      MemoOKP interp S g P u := by
  obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
  rw [hser]; intro u hu
  rcases List.mem_singleton.mp hu with rfl
  exact memoP_lit_short hShort (by omega)

theorem memoP_slowNat_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x) :
    ∀ (n : Nat) (u : DY.Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      MemoOKP interp S g P u
  | 0, u, hu => by rw [slowNat_serialize_zero] at hu; exact memoP_bool_serialize hShort false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ] at hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact memoP_bool_serialize hShort true u h1
    · exact memoP_slowNat_serialize hShort n u h2

theorem memoP_slowString_party {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x)
    {p : String} (hp : p = "alice" ∨ p = "bob") :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize p,
      MemoOKP interp S g P u := by
  intro u hu; rw [slowString_serialize_eq] at hu
  rcases List.mem_append.mp hu with h1 | h2
  · exact memoP_slowNat_serialize hShort p.utf8ByteSize u h1
  · rcases List.mem_singleton.mp h2 with rfl
    rcases hp with rfl | rfl
    · exact memoP_lit_short hShort (by rw [alice_utf8_sizes.2]; decide)
    · exact memoP_lit_short hShort (by rw [bob_utf8_sizes.2]; decide)

theorem memoP_uint32_serialize {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x)
    (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x,
      MemoOKP interp S g P u := by
  obtain ⟨ba, hsz, hser⟩ := uint32_serialize_singleton x
  rw [hser]; intro u hu
  rcases List.mem_singleton.mp hu with rfl
  exact memoP_lit_short hShort (by omega)

theorem memoP_concatPrefixes_suffix {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hSfx : ∀ x, assumedInjective x.1 = false → [0x01#8, 0x00#8] <:+ x.2.2 → P x)
    (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ u ∈ ps, MemoOKP interp S g P u)
    (hs_sm : MemoOKP interp S g P s)
    (hs_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s) :
    MemoOKP interp S g P (_root_.Comparse.concatPrefixes ps s) ∧
      ([0x01#8, 0x00#8] <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)) := by
  induction ps with
  | nil => rw [concatPrefixes_nil]; exact ⟨hs_sm, hs_sfx⟩
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    obtain ⟨htl_sm, pfx, htl_sfx⟩ := ih (fun u hu => hps u (List.mem_cons_of_mem _ hu))
    have hsfx : [0x01#8, 0x00#8] <:+
        gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) :=
      ⟨gamma interp S g p ++ pfx, by rw [gamma_concat, List.append_assoc, htl_sfx]⟩
    refine ⟨fun x hx => ?_, hsfx⟩
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxp | hxtl
    · exact hSfx x (by rw [hx1]; exact ai_concat_eq _ _) (by rwa [hx2])
    · exact hps p List.mem_cons_self x hxp
    · exact htl_sm x hxtl

theorem memoP_recvTail {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x)
    (hSfx : ∀ x, assumedInjective x.1 = false → [0x01#8, 0x00#8] <:+ x.2.2 → P x)
    {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    MemoOKP interp S g P (recvTailTerm c) ∧
      ([0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c)) := by
  have hemp : (_root_.Comparse.BytesLike.empty : DY.Bytes) =
      DY.Literal.literalToBytes ByteArray.empty := rfl
  obtain ⟨k, hk_rIdx⟩ : ∃ k, c.rIdx = k + 1 := ⟨c.rIdx - 1, by omega⟩
  obtain ⟨mid, hr_eq0⟩ := slowNat_pos_split k
  have hr_eq : (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize
      c.rIdx = mid ++ [litByte 1, litByte 0] := by rw [hk_rIdx]; exact hr_eq0
  let s0 := DY.Concat.concat (litByte 0) _root_.Comparse.BytesLike.empty
  let s1 := DY.Concat.concat (litByte 1) s0
  have hs0_g : gamma interp S g s0 = [0x00#8] := by
    dsimp only [s0]; rw [gamma_concat, gamma_litByte_eq, hemp, gamma_literalToBytes_eq]; decide +kernel
  have hs0_sm : MemoOKP interp S g P s0 := fun x hx => by
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · exact hShort x (by rw [hx1]; exact ai_concat_eq _ _)
        (by rw [hx2]; change (gamma interp S g s0).length < 8; rw [hs0_g]; decide)
    · exact memoP_lit_short hShort (ba := ⟨#[0]⟩) (by decide) x hxa
    · rw [hemp] at hxb; exact memoP_lit_short hShort (ba := ByteArray.empty) (by decide) x hxb
  have hs1_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s1 :=
    ⟨[], by dsimp only [s1]; rw [List.nil_append, gamma_concat, gamma_litByte_eq, hs0_g]; decide +kernel⟩
  have hs1_sm : MemoOKP interp S g P s1 := fun x hx => by
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · exact hSfx x (by rw [hx1]; exact ai_concat_eq _ _) (by rwa [hx2])
    · exact memoP_lit_short hShort (ba := ⟨#[1]⟩) (by decide) x hxa
    · exact hs0_sm x hxb
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize c.index ++ mid) s1 := by
    unfold recvTailTerm; rw [hr_eq, ← List.append_assoc, ← concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  refine memoP_concatPrefixes_suffix hSfx _ (fun u hu => ?_) hs1_sm hs1_sfx
  rcases List.mem_append.mp hu with hu32 | hmid_u
  · exact memoP_uint32_serialize hShort c.index u hu32
  · exact memoP_slowNat_serialize hShort c.rIdx u (by rw [hr_eq]; exact List.mem_append_left _ hmid_u)

theorem memoP_trState_of_dr {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x)
    (hSfx : ∀ x, assumedInjective x.1 = false → [0x01#8, 0x00#8] <:+ x.2.2 → P x)
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant)
    (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : MemoOKP interp S g P ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      MemoOKP interp S g P u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      MemoOKP interp S g P c.ratchetKey ∧ MemoOKP interp S g P c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    MemoOKP interp S g P (DY.Comparse.serialize ls) := by
  have hrecv_eq : ls.state.recv = ls₀.state.recv := congrArg (·.recv) hdr
  have hanchor : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hrecv_eq, hlast]
  obtain ⟨htail_sm, pfx_tail, htail_sfx⟩ := memoP_recvTail (interp := interp) (S := S) (g := g)
    hShort hSfx hrIdx
  have hck_sm : MemoOKP interp S g P cLast.chainKey := (hrecv cLast (List.mem_of_getLast? hlast)).2
  intro x hx
  rcases serialize_localTR_memo interp S g ls hx with ⟨u, hu, hmx⟩ | ⟨hnai, pfx_sp, hsp⟩
  · have hu_sm : MemoOKP interp S g P u := by
      unfold trStateProxyRoots at hu; rw [hanchor, hpart] at hu; dsimp only at hu
      have hpeer : ls.state.peer = ls₀.state.peer := congrArg (·.peer) hdr
      have hmyIk : ls.state.myIk = ls₀.state.myIk := congrArg (·.myIk) hdr
      have hpeerIk : ls.state.peerIk = ls₀.state.peerIk := congrArg (·.peerIk) hdr
      have hrk : ls.state.rk = ls₀.state.rk := congrArg (·.rk) hdr
      have hdhs : ls.state.dhs = ls₀.state.dhs := congrArg (·.dhs) hdr
      have hcks : ls.state.cks = ls₀.state.cks := congrArg (·.cks) hdr
      have hsid : ls.state.sid = ls₀.state.sid := congrArg (·.sid) hdr
      rw [hpeer, hmyIk, hpeerIk, hrk, hdhs, hcks, hsid, hrecv_eq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hu
      rcases hu with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
      · exact memoP_bool_serialize hShort true u h1
      · exact memoP_bool_serialize hShort false u h2
      · exact memoP_slowString_party hShort hp_party u h3
      · exact memoP_slowString_party hShort hp_peer u h4
      · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
      · exact memoP_uint32_serialize hShort ls.state.ns u h6
      · exact memoP_uint32_serialize hShort ls.state.pn u h7
      · subst h8; exact hcore _ (by simp)
      · exact memoP_slowNat_serialize hShort ls.state.rIdx u h9
      · rcases h10 with rfl | rfl | rfl | rfl
        · exact hspqr
        · exact memoP_lit_short hShort (ba := ByteArray.empty) (by decide)
        · exact hck_sm
        · exact htail_sm
      · obtain ⟨c, hc_mem, hc_u⟩ := h11
        rcases hc_u with ((rfl | rfl) | hidx) | hridx
        · exact (hrecv c hc_mem).1
        · exact (hrecv c hc_mem).2
        · exact memoP_uint32_serialize hShort c.index u hidx
        · exact memoP_slowNat_serialize hShort c.rIdx u hridx
    exact hu_sm x hmx
  · rw [hanchor] at hsp; dsimp only at hsp
    exact hSfx x hnai ⟨pfx_sp ++ gamma interp S g cLast.chainKey ++ pfx_tail, by
      rw [List.append_assoc, List.append_assoc, htail_sfx, hsp]⟩

theorem memoP_symDec {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {P : DY.Bytes × DY.Bytes × HwBytes → Prop} {k iv ct pt : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some pt)
    (hct : MemoOKP interp S g P ct) :
    MemoOKP interp S g P pt := by
  have hct_eq : ct = DY.SymEnc.symEnc k iv pt := by
    dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
    split at hdec
    · next key' iv' msg hv =>
      split_ifs at hdec with h
      rcases h with ⟨rfl, rfl⟩
      cases hdec
      have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
      change ct.view? DY.SymEnc.Enc.SubF = some { key := k, iv := iv, msg := pt } at hv
      rw [hv] at hpv
      exact hpv.symm
    · cases hdec
  rw [hct_eq] at hct
  intro x hx; apply hct x; unfold gamma' at hx ⊢
  rw [show DY.SymEnc.symEnc k iv pt =
        ({ key := k, iv := iv, msg := pt } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeSym interp)
        (concretizeAll interp S g)]
  simp only [DY.Libsignal.Composed.Refinement.concretizeSym,
    DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (Or.inr hx))

theorem memoP_trialTerms {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {P : DY.Bytes × DY.Bytes × HwBytes → Prop}
    {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, MemoOKP interp S g P t)
    (hct : MemoOKP interp S g P msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      MemoOKP interp S g P (trMsgKeys salt seed).cipherKey ∧
      MemoOKP interp S g P (trMsgKeys salt seed).macKey ∧
      MemoOKP interp S g P (trMsgKeys salt seed).iv ∧
      MemoOKP interp S g P (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, MemoOKP interp S g P t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hextra t ht
  · cases hs : ctx.seed? with
    | none => rw [hs] at ht; cases ht
    | some seed =>
      rw [hs, List.mem_flatMap] at ht
      rcases ht with ⟨salt, hsalt, ht⟩
      obtain ⟨hck, hmk, hiv, hmac_ok⟩ := hbody seed hs salt hsalt
      rcases List.mem_append.mp ht with ht | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        exacts [hck, hmk, hiv, hmac_ok]
      · cases hdec : DY.SymEnc.symDec (trMsgKeys salt seed).cipherKey (trMsgKeys salt seed).iv
            msg.ciphertext with
        | none => rw [hdec] at ht; cases ht
        | some pt =>
          rw [hdec] at ht
          simp only [Option.toList, List.mem_singleton] at ht
          subst ht
          exact memoP_symDec hdec hct

/-! ## 2. `SafeEntryReal`, `SafeMemoReal`, and `¬ MemoCollisionOn` Soundness -/

@[expose] def SafeEntryReal (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes)
    (master : List CandEntry) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧ (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ c ∈ master, EntryCovered pts shapeFn c x)

abbrev SafeMemoReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (master : List CandEntry)
    (b : DY.Bytes) : Prop :=
  MemoOKP interp S g (SafeEntryReal pts shapeFn master) b

theorem safeEntryReal_short {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {master : List CandEntry} (x : DY.Bytes × DY.Bytes × HwBytes)
    (hnai : assumedInjective x.1 = false) (hlt : x.2.2.length < 8) :
    SafeEntryReal pts shapeFn master x :=
  Or.inr (Or.inl ⟨hnai, Or.inl hlt⟩)

theorem safeEntryReal_sfx {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {master : List CandEntry} (x : DY.Bytes × DY.Bytes × HwBytes)
    (hnai : assumedInjective x.1 = false) (hsfx : [0x01#8, 0x00#8] <:+ x.2.2) :
    SafeEntryReal pts shapeFn master x :=
  Or.inr (Or.inl ⟨hnai, Or.inr hsfx⟩)

@[expose] def forceCandList {α : Type} :
    List CandEntry → List CandEntry → (List CandEntry → α) → α
  | [], acc, k => k acc.reverse
  | c :: cs, acc, k =>
    forceListBV8 c.bytes fun bs =>
      forceCandList cs ({ c with bytes := bs } :: acc) k

theorem forceCandList_eq {α : Type} :
    ∀ (cs acc : List CandEntry) (k : List CandEntry → α),
      forceCandList cs acc k = k (acc.reverse ++ cs)
  | [], acc, k => by simp [forceCandList]
  | c :: cs, acc, k => by
    unfold forceCandList
    rw [forceListBV8_eq, show { c with bytes := c.bytes } = c from rfl,
      forceCandList_eq cs (c :: acc) k, List.reverse_cons, List.append_assoc, List.singleton_append]

@[expose] def masterCandOk (master : List CandEntry) : Bool :=
  forceCandList master [] fun ms =>
  (ms.all fun c => !c.ai || c.isPt || decide (8 ≤ c.bytes.length)) &&
  (ms.all fun c₁ =>
    !c₁.ai || !(decide (2 ≤ c₁.bytes.length) &&
      (c₁.bytes.drop (c₁.bytes.length - 2) == [0x01#8, 0x00#8]))) &&
  (ms.all fun c₁ => ms.all fun c₂ => candPairSafe c₁ c₂)

@[expose] def masterCandOkTrie (master : List CandEntry) : Bool :=
  withForcedList master [] fun ms =>
  (ms.all fun c => !c.ai || c.isPt || decide (8 ≤ c.bytes.length)) &&
  noCandCollisionHsBool ms ms [[0x01#8, 0x00#8]]

private theorem not_memoCollisionOn_of_safeMemoReal_core
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hAi8 : ∀ {c : CandEntry}, c ∈ master → c.ai = true → c.isPt = false → 8 ≤ c.bytes.length)
    (hNo0100 : ∀ {c : CandEntry}, c ∈ master → c.ai = true → ¬ ([0x01#8, 0x00#8] <:+ c.bytes))
    (hPairs : ∀ {c₁ c₂ : CandEntry}, c₁ ∈ master → c₂ ∈ master →
      c₁.bytes = c₂.bytes → candPairSafe c₁ c₂ = true)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  set pts := plaintextTerms vis ++ newPts
  have hs₁ : SafeEntryReal pts shapeFn master x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw; exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : SafeEntryReal pts shapeFn master x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p; exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n; exact hNew t₂ ht₂ x₂ hmx₂
  have hMix : ∀ {a b : DY.Bytes × DY.Bytes × HwBytes},
      a.2.2 = b.2.2 → (assumedInjective a.1 = true ∨ assumedInjective b.1 = true) →
      (a.1 ∈ pts → b.1 ∉ pts ∧ assumedInjective b.1 = true ∧ ¬known b.1) →
      (b.1 ∈ pts → a.1 ∉ pts ∧ assumedInjective a.1 = true ∧ ¬known a.1) →
      ((a.1 ∈ pts ∧ a.2.2.length < 8) ∨
       (assumedInjective a.1 = false ∧ (a.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ a.2.2))) →
      (∃ c ∈ master, EntryCovered pts shapeFn c b) → False := by
    rintro a b hab hji hpa hpb (⟨hma, hlena⟩ | ⟨hnaia, hnia⟩) ⟨c, hc, hcov⟩
    · have hai := hcov.2.1 (hpa hma).2.1
      cases hptc : c.isPt
      · have h8 := hAi8 hc hai hptc; rw [hcov.1, ← hab] at h8; omega
      · exact (hpa hma).1 (hcov.2.2.2 hptc)
    · have hai : c.ai = true := by rcases hji with h | h <;> [simp [hnaia] at h; exact hcov.2.1 h]
      cases hptc : c.isPt
      · rcases hnia with hlta | hsfxa
        · have h8 := hAi8 hc hai hptc; rw [hcov.1, ← hab] at h8; omega
        · rw [hab, ← hcov.1] at hsfxa; exact hNo0100 hc hai hsfxa
      · have := (hpb (hcov.2.2.2 hptc)).2.1; simp [hnaia] at this
  rcases hs₁ with h1 | h1 | ⟨c₁, hc₁_mem, hc₁_cov⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | hc₂
    · exact (hpt₁ h1.1).1 hm₂
    · have := (hpt₁ h1.1).2.1; simp [hnai₂] at this
    · exact hMix hbytes hinj hpt₁ hpt₂ (Or.inl h1) hc₂
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | hc₂
    · have := (hpt₂ hm₂).2.1; simp [h1.1] at this
    · rcases hinj with h | h <;> simp_all
    · exact hMix hbytes hinj hpt₁ hpt₂ (Or.inr h1) hc₂
  · rcases hs₂ with h2 | h2 | ⟨c₂, hc₂_mem, hc₂_cov⟩
    · exact hMix hbytes.symm hinj.symm hpt₂ hpt₁ (Or.inl h2) ⟨c₁, hc₁_mem, hc₁_cov⟩
    · exact hMix hbytes.symm hinj.symm hpt₂ hpt₁ (Or.inr h2) ⟨c₁, hc₁_mem, hc₁_cov⟩
    · have hb_eq : c₁.bytes = c₂.bytes := hc₁_cov.1.trans (hbytes.trans hc₂_cov.1.symm)
      exact candPairSafe_sound hc₁_cov hc₂_cov (hPairs hc₁_mem hc₂_mem hb_eq)
        ⟨hsh, hinj, hpt₁, hpt₂, hbytes⟩

theorem not_memoCollisionOn_of_safeMemoReal
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hok : masterCandOk master = true)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold masterCandOk at hok
  rw [forceCandList_eq, List.reverse_nil, List.nil_append] at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hLen8All, hAnchorAll⟩, hPairsAll⟩
  refine not_memoCollisionOn_of_safeMemoReal_core ?_ ?_ ?_ hPref hNew
  · intro c hc hai hptf; have h := List.all_eq_true.mp hLen8All c hc; simp [hai, hptf] at h; exact h
  · intro c hc hai ⟨pfx, heq⟩
    have h := List.all_eq_true.mp hAnchorAll c hc
    simp only [hai, Bool.not_true, Bool.false_or] at h
    have h2 : 2 ≤ c.bytes.length := by rw [← heq, List.length_append]; simp
    have hd : c.bytes.drop (c.bytes.length - 2) = [0x01#8, 0x00#8] := by
      rw [← heq, show (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length by rw [List.length_append]; simp,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append, Nat.sub_self, List.drop_zero]
    simp [h2, hd] at h
  · intro c₁ c₂ hc₁ hc₂ _; exact List.all_eq_true.mp (List.all_eq_true.mp hPairsAll c₁ hc₁) c₂ hc₂

theorem not_memoCollisionOn_of_safeMemoReal_trie
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hok : masterCandOkTrie master = true)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  unfold masterCandOkTrie noCandCollisionHsBool at hok
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
    withForcedList_eq, List.reverse_nil, List.nil_append,
    withForcedList_eq, List.reverse_nil, List.nil_append, forceTrieOnce_eq] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hLen8All, hAnchorAll, hPairsAll⟩ := hok
  refine not_memoCollisionOn_of_safeMemoReal_core ?_ ?_ ?_ hPref hNew
  · intro c hc hai hptf; have h := List.all_eq_true.mp hLen8All c hc; simp [hai, hptf] at h; exact h
  · intro c hc hai ⟨pfx, heq⟩
    have h := List.all_eq_true.mp hAnchorAll c hc
    simp only [hai, Bool.not_true, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true] at h
    have h2 : 2 ≤ c.bytes.length := by rw [← heq, List.length_append]; simp
    have hd : c.bytes.drop (c.bytes.length - 2) = [0x01#8, 0x00#8] := by
      rw [← heq, show (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length by rw [List.length_append]; simp,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append, Nat.sub_self, List.drop_zero]
    simp [h2, hd] at h
  · intro c₁ c₂ hc₁ hc₂ hb_eq
    have hbuck : c₂ ∈ trieBucket
        ((master ++ master).foldl
          (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
        (firstTwoBytesKey c₁.bytes) := by
      rw [show firstTwoBytesKey c₁.bytes = firstTwoBytesKey c₂.bytes by rw [hb_eq]]
      exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) _ (emptyTrie 8) c₂
        (Or.inl (List.mem_append_left _ hc₂))
    exact List.all_eq_true.mp (List.all_eq_true.mp hPairsAll c₁ hc₁) c₂ hbuck

/-! ## 3. Parameterized `SafeAndBytes` Combinator Library -/

abbrev mkAi (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := false, bytes := bs }

abbrev mkPt (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := true, bytes := bs }

abbrev mkNai (bs : HwBytes) : CandEntry :=
  { shapeTag := 0, ai := false, isPt := false, bytes := bs }

@[expose] def concatPrefixesBs : List HwBytes → HwBytes → HwBytes
  | [], s => s
  | p :: ps, s => p ++ concatPrefixesBs ps s

@[expose] def concatPrefixesCands : List HwBytes → HwBytes → List CandEntry
  | [], _ => []
  | p :: ps, s => mkNai (p ++ concatPrefixesBs ps s) :: concatPrefixesCands ps s

@[expose] def SafeAndBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (master : List CandEntry)
    (bs : HwBytes) (t : DY.Bytes) : Prop :=
  gamma interp S g t = bs ∧ SafeMemoReal interp S g pts shapeFn master t

theorem sab_congr_bs {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {bs₁ bs₂ : HwBytes} {t : DY.Bytes}
    (h : SafeAndBytes interp S g pts shapeFn master bs₁ t) (heq : bs₁ = bs₂) :
    SafeAndBytes interp S g pts shapeFn master bs₂ t := ⟨h.1.trans heq, h.2⟩

theorem sab_congr_term {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {bs : HwBytes} {t₁ t₂ : DY.Bytes}
    (h : SafeAndBytes interp S g pts shapeFn master bs t₁) (heq : t₂ = t₁) :
    SafeAndBytes interp S g pts shapeFn master bs t₂ := heq ▸ h

theorem sab_node_ai {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {tag : Nat} {bsRaw bsOut : HwBytes} {t self sh : DY.Bytes} {kids : List ConcretizedTerm}
    (heval : gamma' interp S g t = node bsRaw self sh kids)
    (hbs : bsRaw = bsOut)
    (hsh : tag ≠ 0 → (gamma' interp S g t).shape = shapeFn tag)
    (hmem : mkAi tag bsOut ∈ master)
    (hkids : ∀ k ∈ kids, ∀ x ∈ k.memo, SafeEntryReal pts shapeFn master x) :
    SafeAndBytes interp S g pts shapeFn master bsOut t := by
  subst hbs
  refine ⟨by unfold gamma; rw [heval]; rfl, fun x hx => ?_⟩
  rw [heval] at hx
  rcases List.mem_cons.mp hx with rfl | hrest
  · exact Or.inr (Or.inr ⟨mkAi tag bsRaw, hmem,
      ⟨rfl, fun _ => rfl, fun hnz => by have := hsh hnz; rw [heval] at this; exact this,
       fun h => Bool.noConfusion h⟩⟩)
  · obtain ⟨k, hk, hxk⟩ := List.mem_flatMap.mp hrest; exact hkids k hk x hxk

theorem sab_opaque {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {bsRaw bsOut : HwBytes} {t : DY.Bytes} {kids : List ConcretizedTerm}
    (heval : gamma' interp S g t = opaqueNode bsRaw kids)
    (hbs : bsRaw = bsOut)
    (hkids : ∀ k ∈ kids, ∀ x ∈ k.memo, SafeEntryReal pts shapeFn master x) :
    SafeAndBytes interp S g pts shapeFn master bsOut t := by
  subst hbs
  refine ⟨by unfold gamma; rw [heval]; rfl, fun x hx => ?_⟩
  rw [heval] at hx; obtain ⟨k, hk, hxk⟩ := List.mem_flatMap.mp hx; exact hkids k hk x hxk

theorem sab_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes} (hsz : sz ≠ 0)
    (hγ : gamma interp S g (randTerm ts sz) = bs)
    (hsh : tag ≠ 0 → randTerm ts sz = shapeFn tag)
    (hpt : isPt = true → randTerm ts sz ∈ pts)
    (hmem : ({ shapeTag := tag, ai := true, isPt := isPt, bytes := bs } : CandEntry) ∈ master) :
    SafeAndBytes interp S g pts shapeFn master bs (randTerm ts sz) := by
  refine ⟨hγ, fun x hx => ?_⟩
  rw [gamma'_randTerm_nz interp S g hsz] at hx
  dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  have hσ : g.σ ts sz = bs := by rw [← gamma_randTerm_nz interp S g hsz, hγ]
  exact Or.inr (Or.inr ⟨_, hmem, ⟨hσ.symm, fun _ => rfl, hsh, hpt⟩⟩)

theorem sab_lit_short {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ba : ByteArray} {bs : HwBytes} (h : ba.size < 8) (hob : ofByteArray ba = bs) :
    SafeAndBytes interp S g pts shapeFn master bs (DY.Literal.literalToBytes ba) :=
  ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob,
    memoP_lit_short safeEntryReal_short h⟩

theorem sab_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ba : ByteArray} {bs : HwBytes} (hob : ofByteArray ba = bs) (hmem : mkNai bs ∈ master) :
    SafeAndBytes interp S g pts shapeFn master bs (DY.Literal.literalToBytes ba) := by
  refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, fun x hx => ?_⟩
  rw [gamma'_literalToBytes] at hx; dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  refine Or.inr (Or.inr ⟨mkNai bs, hmem, ⟨hob.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
  intro h; dsimp only at h; rw [assumedInjective_lit ba] at h; cases h

theorem sab_litOf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {bs : HwBytes} (hmem : mkNai bs ∈ master) :
    SafeAndBytes interp S g pts shapeFn master bs (litOf bs) := by
  refine ⟨gamma_litOf_eq interp S g bs, fun x hx => ?_⟩
  rw [gamma'_litOf] at hx; dsimp only [node, List.flatMap_nil] at hx
  rcases List.mem_singleton.mp hx with rfl
  refine Or.inr (Or.inr ⟨mkNai bs, hmem, ⟨rfl, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
  intro h; dsimp only at h; rw [assumedInjective_litOf bs] at h; cases h

theorem sab_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) {bsA bsB : HwBytes} {a b : DY.Bytes}
    (ha : SafeAndBytes interp S g pts shapeFn master bsA a)
    (hb : SafeAndBytes interp S g pts shapeFn master bsB b)
    (hmem : mkNai bsOut ∈ master) (hout : bsA ++ bsB = bsOut := by rfl) :
    SafeAndBytes interp S g pts shapeFn master bsOut (DY.Concat.concat a b) := by
  have hγ : gamma interp S g (DY.Concat.concat a b) = bsOut := by rw [gamma_concat, ha.1, hb.1, hout]
  refine ⟨hγ, fun x hx => ?_⟩
  rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
  · refine Or.inr (Or.inr ⟨mkNai bsOut, hmem, ⟨?_, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
    · rw [hx2]; exact hγ.symm
    · intro h; rw [hx1, ai_concat_eq] at h; cases h
  · exact ha.2 x hxa
  · exact hb.2 x hxb

theorem sab_concatPrefixes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {psBs : List HwBytes} {ps : List DY.Bytes} {bsS : HwBytes} {s : DY.Bytes}
    (hall : List.Forall₂ (SafeAndBytes interp S g pts shapeFn master) psBs ps)
    (hs : SafeAndBytes interp S g pts shapeFn master bsS s)
    (hsub : ∀ c ∈ concatPrefixesCands psBs bsS, c ∈ master) :
    SafeAndBytes interp S g pts shapeFn master (concatPrefixesBs psBs bsS)
      (_root_.Comparse.concatPrefixes ps s) := by
  induction hall with
  | nil => rw [concatPrefixes_nil]; exact hs
  | @cons p _ ps _ hp _ ih =>
    rw [concatPrefixes_cons]
    exact sab_concat (p ++ concatPrefixesBs ps bsS) hp
      (ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc))) (hsub _ List.mem_cons_self)

theorem sab_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hReal : RealPrimsMatch interp) {tag : Nat} {bsSk : HwBytes} {sk : DY.Bytes}
    (hsk : SafeAndBytes interp S g pts shapeFn master bsSk sk) (hlen : bsSk.length = 32)
    (hsh : tag ≠ 0 → (gamma' interp S g (dhPk sk)).shape = shapeFn tag)
    (hmem : mkAi tag bsOut ∈ master) (hout : x25519PubBytesFast bsSk = bsOut := by rfl) :
    SafeAndBytes interp S g pts shapeFn master bsOut (dhPk sk) := by
  have hsk32 : (gamma interp S g sk).length = 32 := by rw [hsk.1]; exact hlen
  exact sab_node_ai (gamma'_dhPk_real S g hReal hsk32)
    (by change x25519PubBytesFast (gamma interp S g sk) = bsOut; rw [hsk.1, hout]) hsh hmem
    (fun k hk => by rcases List.mem_singleton.mp hk with rfl; exact hsk.2)

theorem sab_agree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {tag : Nat} {bs1 bs2 bsPk1 bsPk2 : HwBytes} {sk1 sk2 : DY.Bytes}
    (hsk1 : SafeAndBytes interp S g pts shapeFn master bs1 sk1)
    (hsk2 : SafeAndBytes interp S g pts shapeFn master bs2 sk2)
    (hpk1 : SafeAndBytes interp S g pts shapeFn master bsPk1 (dhPk sk1))
    (hpk2 : SafeAndBytes interp S g pts shapeFn master bsPk2 (dhPk sk2))
    (hlen1 : bs1.length = 32) (hlen2 : bs2.length = 32)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.Libsignal.PQXDH.agree (dhPk sk2) sk1)).shape = shapeFn tag)
    (hmem : mkAi tag bsOut ∈ master) (hout : x25519DhBytesFast bs1 bsPk2 = bsOut := by rfl) :
    SafeAndBytes interp S g pts shapeFn master bsOut (DY.Libsignal.PQXDH.agree (dhPk sk2) sk1) := by
  have hsk1_32 : (gamma interp S g sk1).length = 32 := by rw [hsk1.1]; exact hlen1
  have hsk2_32 : (gamma interp S g sk2).length = 32 := by rw [hsk2.1]; exact hlen2
  have hpk2_eq : x25519PubBytesFast bs2 = bsPk2 := by
    rw [← hsk2.1, ← gamma_dhPk_real S g hReal hsk2_32, hpk2.1]
  have hγ_ag := gamma_agree_dhPk_real S g hc hReal hsk1_32 hsk2_32
  rw [hsk1.1, hsk2.1, hpk2_eq, hout] at hγ_ag
  set u := DY.Libsignal.PQXDH.agree (dhPk sk2) sk1
  have hu_eq : u = if sk1 ≤ sk2 then
        ({ pk := dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := dhPk sk1, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [u]; unfold DY.X25519.agree; rw [x25519Key_dhPk_eq sk2]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    have hview : (dhPk sk2).view? DY.DiffieHellman.DhPk.SubF =
        some ({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes) :=
      DY.BytesView.view_pack ({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    rw [hview]; rfl
  have hpk1_len : (gamma interp S g (dhPk sk1)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk1_32, x25519PubBytesFast_length]
  have hpk2_len : (gamma interp S g (dhPk sk2)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk2_32, x25519PubBytesFast_length]
  have hbranch : ∀ {pk sk : DY.Bytes} {bsPk bsSk : HwBytes},
      u = ({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack →
      (gamma interp S g pk).length = 32 → (gamma interp S g sk).length = 32 →
      SafeAndBytes interp S g pts shapeFn master bsPk pk →
      SafeAndBytes interp S g pts shapeFn master bsSk sk →
      SafeAndBytes interp S g pts shapeFn master bsOut u := by
    intro pk sk _ _ hu_p hpk_l hsk_l hpk_s hsk_s
    have hdh := gamma'_dh_pack_real S g hReal hpk_l hsk_l; rw [← hu_p] at hdh
    have hb : (gamma' interp S g u).bytes = bsOut := hγ_ag; rw [hdh] at hb
    exact sab_node_ai hdh hb hsh hmem (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl; exact hpk_s.2; exact hsk_s.2)
  by_cases hord : sk1 ≤ sk2
  · exact hbranch (by rw [hu_eq]; simp [hord]) hpk2_len hsk1_32 hpk2 hsk1
  · exact hbranch (by rw [hu_eq]; simp [hord]) hpk1_len hsk2_32 hpk1 hsk2

theorem sab_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hReal : RealPrimsMatch interp) {tag : Nat} {bsS bsI : HwBytes}
    {salt ikm : DY.Bytes}
    (hs : SafeAndBytes interp S g pts shapeFn master bsS salt)
    (hi : SafeAndBytes interp S g pts shapeFn master bsI ikm)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.KdfExtract.kdfExtract salt ikm)).shape = shapeFn tag)
    (hmem : mkAi tag bsOut ∈ master) (hout : hmacSha256Fast bsS bsI = bsOut := by rfl) :
    SafeAndBytes interp S g pts shapeFn master bsOut (DY.KdfExtract.kdfExtract salt ikm) :=
  sab_node_ai (gamma'_kdfExtract_real S g hReal salt ikm)
    (by change hmacSha256Fast (gamma interp S g salt) (gamma interp S g ikm) = bsOut
        rw [hs.1, hi.1, hout]) hsh hmem (fun k hkm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl; exact hs.2; exact hi.2)

theorem sab_symEnc {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) (hReal : RealPrimsMatch interp) {tag : Nat} {bsK bsIv bsM : HwBytes}
    {k iv m : DY.Bytes}
    (hk : SafeAndBytes interp S g pts shapeFn master bsK k)
    (hiv : SafeAndBytes interp S g pts shapeFn master bsIv iv)
    (hm : SafeAndBytes interp S g pts shapeFn master bsM m)
    (hk32 : bsK.length = 32) (hiv16 : 16 ≤ bsIv.length)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.SymEnc.symEnc k iv m)).shape = shapeFn tag)
    (hmem : mkAi tag bsOut ∈ master) (hout : aesCbcEncryptFast bsK bsIv bsM = bsOut := by rfl) :
    SafeAndBytes interp S g pts shapeFn master bsOut (DY.SymEnc.symEnc k iv m) := by
  have hk_len : (gamma interp S g k).length = 32 := by rw [hk.1]; exact hk32
  have hiv_len : 16 ≤ (gamma interp S g iv).length := by rw [hiv.1]; exact hiv16
  exact sab_node_ai (gamma'_symEnc_real (m := m) S g hReal hk_len hiv_len)
    (by change aesCbcEncryptFast (gamma interp S g k) (gamma interp S g iv) (gamma interp S g m) = bsOut
        rw [hk.1, hiv.1, hm.1, hout]) hsh hmem (fun c hcm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | rfl | rfl; exact hk.2; exact hiv.2; exact hm.2)

theorem sab_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (bsOut : HwBytes) {tag : Nat} {bsA : HwBytes} {a : DY.Bytes}
    (ha : SafeAndBytes interp S g pts shapeFn master bsA a)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.Trunc.trunc8 a)).shape = shapeFn tag)
    (hmem : mkAi tag bsOut ∈ master) (hout : bsA.take 8 = bsOut := by rfl) :
    SafeAndBytes interp S g pts shapeFn master bsOut (DY.Trunc.trunc8 a) :=
  sab_node_ai (gamma'_trunc8 interp S g a)
    (by change (gamma interp S g a).take 8 = bsOut; rw [ha.1, hout]) hsh hmem
    (fun k hk => by rcases List.mem_singleton.mp hk with rfl; exact ha.2)

theorem sab_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ver : UInt8} {rk : DY.Bytes} {c pc : UInt32} {ct pq : DY.Bytes}
    {ev : DY.TrWire.EncodingVariation} {wireBs : HwBytes}
    (hγw : gamma interp S g (DY.TrWire.trWireMsg ver rk c pc ct pq ev) = wireBs)
    (hrk : SafeMemoReal interp S g pts shapeFn master rk)
    (hct : SafeMemoReal interp S g pts shapeFn master ct)
    (hpq : SafeMemoReal interp S g pts shapeFn master pq)
    (hmem : mkNai wireBs ∈ master) :
    SafeAndBytes interp S g pts shapeFn master wireBs (DY.TrWire.trWireMsg ver rk c pc ct pq ev) := by
  have htw := gamma'_trWireMsg interp S g ver rk c pc ct pq ev
  have hbw : (gamma' interp S g (DY.TrWire.trWireMsg ver rk c pc ct pq ev)).bytes = wireBs := hγw
  rw [htw] at hbw
  refine ⟨hγw, fun x hx => ?_⟩
  rw [htw] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxrk | hxct | hxpq
  · refine Or.inr (Or.inr ⟨mkNai wireBs, hmem, ⟨hbw.symm, ?_, fun h => absurd rfl h, fun h => Bool.noConfusion h⟩⟩)
    rw [assumedInjective_trWireMsg]; intro h; cases h
  · exact hrk x hxrk
  · exact hct x hxct
  · exact hpq x hxpq

theorem sab_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {bsSk pkBs : HwBytes} {sk : DY.Bytes}
    (hγpk : gamma interp S g (DY.PQKem.kemPk sk) = pkBs)
    (hsk : SafeAndBytes interp S g pts shapeFn master bsSk sk) :
    SafeAndBytes interp S g pts shapeFn master pkBs (DY.PQKem.kemPk sk) := by
  refine ⟨hγpk, fun x hx => ?_⟩
  rw [gamma'_kemPk] at hx
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  exact hsk.2 x hx

theorem sab_kemEncap {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hReal : RealPrimsMatch interp)
    {tagCt tagSs : Nat} {bsPk bsE ctBs ssBs : HwBytes} {pk e : DY.Bytes}
    (hpk : SafeAndBytes interp S g pts shapeFn master bsPk pk)
    (he : SafeAndBytes interp S g pts shapeFn master bsE e)
    (hpk1568 : bsPk.length = 1568) (he32 : bsE.length = 32)
    (hEnc : CryptoGames.MLKEM.kyber1024Encaps bsPk bsE = (ctBs, ssBs))
    (hshCt : tagCt ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap pk e).1).shape = shapeFn tagCt)
    (hshSs : tagSs ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap pk e).2).shape = shapeFn tagSs)
    (hmemCt : mkAi tagCt ctBs ∈ master) (hmemSs : mkAi tagSs ssBs ∈ master) :
    SafeAndBytes interp S g pts shapeFn master ctBs (DY.PQKem.kemEncap pk e).1 ∧
    SafeAndBytes interp S g pts shapeFn master ssBs (DY.PQKem.kemEncap pk e).2 := by
  have hpk_len : (gamma interp S g pk).length = 1568 := by rw [hpk.1]; exact hpk1568
  have he_len : (gamma interp S g e).length = 32 := by rw [he.1]; exact he32
  let pkV : List.Vector (BitVec 8) 1568 := ⟨gamma interp S g pk, hpk_len⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨gamma interp S g e, he_len⟩
  have henc_i := hReal.2.2.2.2.2.1 pkV eV
  have hEnc' : CryptoGames.MLKEM.kyber1024Encaps (gamma interp S g pk)
      (gamma interp S g e) = (ctBs, ssBs) := by rwa [hpk.1, he.1]
  have hfst : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = ctBs :=
    congrArg Prod.fst hEnc'
  have hsnd : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = ssBs :=
    congrArg Prod.snd hEnc'
  have hct_len : ctBs.length = 1568 := hfst ▸ (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.2
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S g pk, gamma interp S g e] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc_i
  rw [hfst, hsnd] at henc_i
  have hk1 : gamma' interp S g (DY.PQKem.kemEncap pk e).1 =
      node ctBs (DY.PQKem.kemEncap pk e).1
        (DY.PQKem.kemEncap (gamma' interp S g pk).shape (gamma' interp S g e).shape).1
        [gamma' interp S g pk, gamma' interp S g e] := by
    unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
      (concretizeAll interp S g)) = _
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemEncap interp)
      (concretizeAll interp S g)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemEncap]
    change (if (gamma interp S g e).length = 32 then _ else _) = _
    simp only [he_len, ↓reduceIte]
    change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S g pk, gamma interp S g e]).getD []).take 1568) _ _ _ = _
    rw [henc_i, Option.getD_some, List.take_left' hct_len]; rfl
  have hk2 : gamma' interp S g (DY.PQKem.kemEncap pk e).2 =
      node ssBs (DY.PQKem.kemEncap pk e).2
        (DY.PQKem.kemEncap (gamma' interp S g pk).shape (gamma' interp S g e).shape).2
        [gamma' interp S g pk, gamma' interp S g e] := by
    unfold gamma'
    change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
      (concretizeAll interp S g)) = _
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemSS interp S)
      (concretizeAll interp S g)]
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS]
    change (if (gamma interp S g e).length = 32 then _ else _) = _
    simp only [he_len, ↓reduceIte]
    change node (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma interp S g pk, gamma interp S g e]).getD []).drop 1568) _ _ _ = _
    rw [henc_i, Option.getD_some, List.drop_left' hct_len]; rfl
  have hkids : ∀ k ∈ [gamma' interp S g pk, gamma' interp S g e],
      ∀ x ∈ k.memo, SafeEntryReal pts shapeFn master x := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl; exact hpk.2; exact he.2
  exact ⟨sab_node_ai hk1 rfl hshCt hmemCt hkids, sab_node_ai hk2 rfl hshSs hmemSs hkids⟩

theorem sab_kemEncap_bounded {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hReal : RealPrimsMatch interp)
    {tag1 tag2 : Nat} {bsPk bsE ctBs ssBs : HwBytes} {pk e : DY.Bytes}
    (hpk : SafeAndBytes interp S g pts shapeFn master bsPk pk)
    (he : SafeAndBytes interp S g pts shapeFn master bsE e)
    (hpk1568 : bsPk.length = 1568) (he32 : bsE.length = 32)
    (hbEnc : kyber1024EncapsBounded defaultKyberFuel bsPk bsE = some (ctBs, ssBs))
    (hsh1 : tag1 ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap pk e).1).shape = shapeFn tag1)
    (hsh2 : tag2 ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap pk e).2).shape = shapeFn tag2)
    (hmem1 : mkAi tag1 ctBs ∈ master) (hmem2 : mkAi tag2 ssBs ∈ master) :
    SafeAndBytes interp S g pts shapeFn master ctBs (DY.PQKem.kemEncap pk e).1 ∧
    SafeAndBytes interp S g pts shapeFn master ssBs (DY.PQKem.kemEncap pk e).2 := by
  have hpk_len : (gamma interp S g pk).length = 1568 := by rw [hpk.1]; exact hpk1568
  have he_len : (gamma interp S g e).length = 32 := by rw [he.1]; exact he32
  have hb' : kyber1024EncapsBounded defaultKyberFuel (gamma interp S g pk)
      (gamma interp S g e) = some (ctBs, ssBs) := by rwa [hpk.1, he.1]
  have hkids : ∀ k ∈ [gamma' interp S g pk, gamma' interp S g e],
      ∀ x ∈ k.memo, SafeEntryReal pts shapeFn master x := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl; exact hpk.2; exact he.2
  exact ⟨sab_node_ai (gamma'_kemEncap_fst_real S g hReal hpk_len he_len hb') rfl hsh1 hmem1 hkids,
         sab_node_ai (gamma'_kemEncap_snd_real S g hReal hpk_len he_len hb') rfl hsh2 hmem2 hkids⟩

theorem sab_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsA bsP : HwBytes} {a p : DY.Bytes}
    (ha : SafeAndBytes interp S g pts shapeFn master bsA a)
    (hp : SafeAndBytes interp S g pts shapeFn master bsP p) :
    SafeAndBytes interp S g pts shapeFn master (spqrInitFast bsA bsP) (DY.Spqr.spqrInit a p) :=
  sab_opaque (gamma'_spqrInit_real interp g hSpqr a p)
    (by change spqrInitFast (gamma interp S g a) (gamma interp S g p) = _; rw [ha.1, hp.1])
    (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl; exact ha.2; exact hp.2)

theorem sab_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsA bsP bsI : HwBytes} {a p i : DY.Bytes}
    (ha : SafeAndBytes interp S g pts shapeFn master bsA a)
    (hp : SafeAndBytes interp S g pts shapeFn master bsP p)
    (hi : SafeAndBytes interp S g pts shapeFn master bsI i) :
    SafeAndBytes interp S g pts shapeFn master
      (spqrKeyBytes (spqrChainKeyFast bsA bsP bsI)) (DY.Spqr.spqrChainKey a p i) :=
  sab_opaque (gamma'_spqrChainKey_real interp g hSpqr a p i)
    (by change spqrKeyBytes (spqrChainKeyFast (gamma interp S g a) (gamma interp S g p)
          (gamma interp S g i)) = _; rw [ha.1, hp.1, hi.1])
    (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl; exact ha.2; exact hp.2; exact hi.2)

theorem sab_spqrSendState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsSt bsC : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts shapeFn master bsSt st)
    (hc : SafeAndBytes interp S g pts shapeFn master bsC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true) :
    SafeAndBytes interp S g pts shapeFn master (spqrSendStateFast defaultKyberFuel bsSt bsC)
      (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g st) (gamma interp S g c) = true := by
    rwa [hst.1, hc.1]
  exact sab_opaque (gamma'_spqrSendState_real interp g hSpqr hok')
    (by change spqrSendStateFast defaultKyberFuel (gamma interp S g st) (gamma interp S g c) = _
        rw [hst.1, hc.1])
    (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl; exact hst.2; exact hc.2)

theorem sab_spqrSendKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsSt bsC : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts shapeFn master bsSt st)
    (hc : SafeAndBytes interp S g pts shapeFn master bsC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true) :
    SafeAndBytes interp S g pts shapeFn master
      (spqrKeyBytes (spqrSendKeyFast defaultKyberFuel bsSt bsC))
      (({ st := st, coins := c } : DY.Spqr.SendKey.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g st) (gamma interp S g c) = true := by
    rwa [hst.1, hc.1]
  exact sab_opaque (gamma'_spqrSendKey_real interp g hSpqr hok')
    (by change spqrKeyBytes (spqrSendKeyFast defaultKyberFuel (gamma interp S g st)
          (gamma interp S g c)) = _; rw [hst.1, hc.1])
    (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl; exact hst.2; exact hc.2)

theorem sab_spqrSendMsg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsSt bsC : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts shapeFn master bsSt st)
    (hc : SafeAndBytes interp S g pts shapeFn master bsC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true) :
    SafeAndBytes interp S g pts shapeFn master (spqrSendMsgFast defaultKyberFuel bsSt bsC)
      (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have hok' : spqrSendFuelOk defaultKyberFuel (gamma interp S g st) (gamma interp S g c) = true := by
    rwa [hst.1, hc.1]
  exact sab_opaque (gamma'_spqrSendMsg_real interp g hSpqr hok')
    (by change spqrSendMsgFast defaultKyberFuel (gamma interp S g st) (gamma interp S g c) = _
        rw [hst.1, hc.1])
    (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl; exact hst.2; exact hc.2)

theorem sab_spqrSendState_direct {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsSt bsC bsOut : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts shapeFn master bsSt st)
    (hc : SafeAndBytes interp S g pts shapeFn master bsC c)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState bsSt bsC = bsOut) :
    SafeAndBytes interp S g pts shapeFn master bsOut
      (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have h : gamma' interp S g (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) =
      opaqueNode bsOut [gamma' interp S g st, gamma' interp S g c] := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)]
    dsimp only [concretizeSpqrSendState]
    exact congrArg (fun x => opaqueNode x _)
      ((congrFun (congrFun hSpqr.2.2.1 _) _).trans (by
        change Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState
          (gamma interp S g st) (gamma interp S g c) = bsOut
        rw [hst.1, hc.1, hout]))
  exact sab_opaque h rfl (fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl; exact hst.2; exact hc.2)

theorem sab_spqrSendMsg_direct {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsSt bsC bsOut : HwBytes} {st c : DY.Bytes}
    (hst : SafeAndBytes interp S g pts shapeFn master bsSt st)
    (hc : SafeAndBytes interp S g pts shapeFn master bsC c)
    (hout : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg bsSt bsC = bsOut) :
    SafeAndBytes interp S g pts shapeFn master bsOut
      (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have h : gamma' interp S g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      opaqueNode bsOut [gamma' interp S g st, gamma' interp S g c] := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]
    dsimp only [concretizeSpqrSendMsg]
    exact congrArg (fun x => opaqueNode x _)
      ((congrFun (congrFun hSpqr.2.2.2.2.1 _) _).trans (by
        change Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg
          (gamma interp S g st) (gamma interp S g c) = bsOut
        rw [hst.1, hc.1, hout]))
  exact sab_opaque h rfl (fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl; exact hst.2; exact hc.2)

theorem sab_spqrRecvState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsSt bsM : HwBytes} {st m : DY.Bytes}
    (hst : SafeAndBytes interp S g pts shapeFn master bsSt st)
    (hm : SafeAndBytes interp S g pts shapeFn master bsM m)
    (hok : spqrRecvFuelOk defaultKyberFuel bsSt bsM = true) :
    SafeAndBytes interp S g pts shapeFn master (spqrRecvStateFast defaultKyberFuel bsSt bsM)
      (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  have hok' : spqrRecvFuelOk defaultKyberFuel (gamma interp S g st) (gamma interp S g m) = true := by
    rwa [hst.1, hm.1]
  exact sab_opaque (gamma'_spqrRecvState_real interp g hSpqr hok')
    (by change spqrRecvStateFast defaultKyberFuel (gamma interp S g st) (gamma interp S g m) = _
        rw [hst.1, hm.1])
    (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl; exact hst.2; exact hm.2)

theorem gamma_spqrRecvKey_of_sab {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hSpqr : RealSpqrSemantics S) {bsSt bsM : HwBytes} {st m : DY.Bytes}
    (hst : SafeAndBytes interp S g pts shapeFn master bsSt st)
    (hm : SafeAndBytes interp S g pts shapeFn master bsM m)
    (hok : spqrRecvFuelOk defaultKyberFuel bsSt bsM = true) :
    gamma interp S g (({ st := st, msg := m } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bsSt bsM) := by
  have hok' : spqrRecvFuelOk defaultKyberFuel (gamma interp S g st) (gamma interp S g m) = true := by
    rwa [hst.1, hm.1]
  have hrk := gamma'_spqrRecvKey_real interp g hSpqr hok'
  unfold gamma; rw [hrk]
  dsimp only [DY.Libsignal.Composed.Refinement.spqrKeyNode, opaqueNode]
  rw [← gamma, ← gamma, hst.1, hm.1]

end Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit
