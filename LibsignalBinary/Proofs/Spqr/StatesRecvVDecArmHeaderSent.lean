/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics

/-!
# SPQR v1.6.0 `States::recv` VDec Arm 2 `HeaderSent` (`StatesRecvVDecArmHeaderSent`)

VDec proof of Arm 2 (`HeaderSent`, tag `4`,
`blk 22 → {83, 23} → {84 → {131 → 70 → 163, 85 → 87 → 70 → 163}, 116 → 117 → 163, 113 → 117 → 163, 24 → tailCall 8}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent

open Arm64 (leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (Val)
open VDec.Lift (abiCallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States StatesResult Message MessagePayload spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (spqrStatesRecvMachCFG spqrStatesRecvIR)
open LibsignalBinary.Proofs.Spqr.Defs (
  MessageOwn ChunkOwn AuthenticatorOwn SpqrByteVecOwn PolyEncoderOwn PolyDecoderOwn
  PointSliceOwn PolySliceOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts HeaderSentRecvCt1OutOwn headerSentRecvCt1ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_authenticatorOwn relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn relocatable_ptsToU32 relocatable_ptsTo
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv epilogueStateBytes_length hab_4064_bnd hab_ab_bnd hab_ab_al8
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim ptsTo_take_drop_eq
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_eval subPState_u8_ne_true
  statesRecv_lift_spec statesRecvTailPost statesRecvIrPost StatesRecvReaches
  epilogue_163_finish_ok pack_epilogue_result_none ptsToUninit_reclaim_self928
  logFilterOff_ls2 logFilterOff_repack
  messageOwn_open_tag_ne relocatable_chunkedCt1Received_prefix
  epilogueSliceBytes epilogueStateBytes_take512_split epilogueStateBytes_take888_off
)

/-! ## 1. `HeaderSent` Byte-Slice Opener -/

private theorem word64_leBytes32_ne2 (t : BitVec 32) (pad : List (BitVec 8))
    (ht : t = 0#32 ∨ t = 1#32) (hpad : pad.length = 4) :
    word64OfBytesLE (leBytes32 t ++ pad) 0 ≠ 2#64 := by
  intro h
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD 1) h
  rcases pad with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;> simp at hpad
  rcases ht with rfl | rfl <;> (
    simp only [word64OfBytesLE, Arm64.word64OfBytesLE, Arm64.word32OfBytesLE, leBytes32,
      Arm64.leBytes32, List.cons_append, List.nil_append, BitVec.getLsbD_append] at h1
    simp at h1)

private theorem open_polyEncoder_ne2 (block : BitVec 64 → Nat → SepProp)
    (enc : CryptoVerification.LibsignalSpqrV1.PolyEncoder) (ptr : BitVec 64) :
    PolyEncoderOwn block ptr .full enc ⊢
      ∃ₛ (bs400 : List (BitVec 8)) (He : SepProp),
        ⌜bs400.length = 400 ∧ word64OfBytesLE bs400 0 ≠ 2#64 ∧
          ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
            (ptsTo dst .full bs400 ∗ He ⊢ PolyEncoderOwn block dst .full enc)⌝ ∗
        ptsTo ptr .full bs400 ∗ He := by
  let Goal := ∃ₛ (bs400 : List (BitVec 8)) (He : SepProp),
    ⌜bs400.length = 400 ∧ word64OfBytesLE bs400 0 ≠ 2#64 ∧
      ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
        (ptsTo dst .full bs400 ∗ He ⊢ PolyEncoderOwn block dst .full enc)⌝ ∗
    ptsTo ptr .full bs400 ∗ He
  change PolyEncoderOwn block ptr .full enc ⊢ Goal
  dsimp only [PolyEncoderOwn]
  refine sepExists_elim fun pad0 => sepExists_elim fun pad1 =>
    pure_sepConj_elim_left fun ⟨hbnd, hpad0, hpad1⟩ => ?_
  have hbranch : ∀ (t : BitVec 32) (P384 : BitVec 64 → SepProp),
      (t = 0#32 ∨ t = 1#32) → Relocatable 384 P384 →
      (∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
        (ptsToU32 dst .full t ∗ ptsTo (dst + 4#64) .full pad0 ∗
          P384 (dst + 8#64) ∗ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
          ptsTo (dst + 0x18c#64) .full pad1 ⊢ PolyEncoderOwn block dst .full enc)) →
      (ptsToU32 ptr .full t ∗ ptsTo (ptr + 4#64) .full pad0 ∗ P384 (ptr + 8#64) ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢ Goal := by
    intro t P384 ht hrel384 hpack
    have htail392 : Relocatable 392 (fun p =>
        P384 p ∗ ptsToU32 (p + 0x180#64) .full enc.idx ∗ ptsTo (p + 0x184#64) .full pad1) :=
      ((hrel384.seq (relocatable_ptsToU32 enc.idx)).seq (relocatable_ptsTo pad1 hpad1)).congr
        fun _ _ => ⟨by simp only [sepConj_assoc]; exact Entails.rfl,
          by simp only [sepConj_assoc]; exact Entails.rfl⟩
    have hopen392 := htail392 (ptr + 8#64)
      (add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 392) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen392
    refine Entails.trans (by sep_perm : _ ⊢
      (P384 (ptr + 8#64) ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1) ∗ (ptsToU32 ptr .full t ∗ ptsTo (ptr + 4#64) .full pad0)) ?_
    refine Entails.trans (sepConj_mono_left _ hopen392) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs392 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun He => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs392, hrec392⟩ => ?_
    let bs400 := (leBytes32 t ++ pad0) ++ bs392
    have hsplit : ∀ p : BitVec 64, ptsTo p .full bs400 =
        (ptsToU32 p .full t ∗ ptsTo (p + 4#64) .full pad0 ∗ ptsTo (p + 8#64) .full bs392) := by
      intro p; dsimp only [bs400]
      rw [ptsTo_append (by simp [hpad0, hbs392]), ptsTo_append (by simp [hpad0])]
      have h4 : BitVec.ofNat 64 (leBytes32 t).length = 4#64 := by simp
      have h8 : BitVec.ofNat 64 (leBytes32 t ++ pad0).length = 8#64 := by simp [hpad0]
      rw [h4, h8, sepConj_assoc]; rfl
    have hw0 : word64OfBytesLE bs400 0 ≠ 2#64 := by
      rw [← VDec.IR.word64OfBytesLE_readSlice bs400 0]
      have htk : AtomSep.Pure.readSlice bs400 0 8 = leBytes32 t ++ pad0 := by
        dsimp only [bs400, AtomSep.Pure.readSlice]; exact List.take_left' (by simp [hpad0])
      rw [htk]; exact word64_leBytes32_ne2 t pad0 ht hpad0
    dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ bs400)
    refine Entails.trans ?_ (sepExists_intro _ He)
    refine pure_sepConj_intro_left ⟨by simp [bs400, hpad0, hbs392], hw0, fun dst hdst => ?_⟩ ?_
    · rw [hsplit dst]
      have hr := hrec392 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 392) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
      refine Entails.trans ?_ (hpack dst hdst)
      sep_rw [hr]; sep_perm
    · rw [hsplit ptr]; sep_perm
  cases hs : enc.s with
  | points pts =>
    dsimp only; refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpts => ?_
    have hrel := relocatable_pointSliceOwn block pts; rw [hpts] at hrel
    refine Entails.trans (by sep_perm) (hbranch 0#32 _ (Or.inl rfl) hrel fun dst hdst => ?_)
    dsimp only [PolyEncoderOwn]; rw [hs]
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hdst, hpad0, hpad1⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hpts Entails.rfl))))
    sep_perm
  | polys polys =>
    dsimp only; refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpolys => ?_
    have hrel := relocatable_polySliceOwn block polys; rw [hpolys] at hrel
    refine Entails.trans (by sep_perm) (hbranch 1#32 _ (Or.inr rfl) hrel fun dst hdst => ?_)
    dsimp only [PolyEncoderOwn]; rw [hs]
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨hdst, hpad0, hpad1⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hpolys Entails.rfl))))
    sep_perm

/-- Open `ChunkedHeaderSentOwn` (`880` B) into flat `bs880` + frame `H880`, exposing
`word64OfBytesLE bs880 0 ≠ 2#64` and `word64OfBytesLE bs880 472 = s.uc.epoch`. -/
private theorem open_chunkedHeaderSentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (ptr : BitVec 64) :
    ChunkedHeaderSentOwn block ptr .full s ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 880 ∧ word64OfBytesLE bs 0 ≠ 2#64 ∧
          word64OfBytesLE bs 472 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ ChunkedHeaderSentOwn block dst .full s)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [ChunkedHeaderSentOwn, UnchunkedEkSentOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ptr + 0x190#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  have hrel72 := Relocatable.seq (relocatable_authenticatorOwn block s.uc.auth)
    (relocatable_spqrByteVecOwn block s.uc.dk)
  have hopen72 := hrel72 (ptr + 0x190#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 0x190) (n2 := 72) (by omega))
  have hopen_dec := relocatable_polyDecoderOwn block s.receiving_ct1 (ptr + 0x1e0#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 0x1e0) (n2 := 400) (by omega))
  dsimp only at hopen72 hopen_dec
  refine Entails.trans (by sep_perm : _ ⊢
    PolyEncoderOwn block ptr .full s.sending_ek ∗
    (AuthenticatorOwn block (ptr + 0x190#64) .full s.uc.auth ∗
     SpqrByteVecOwn block (ptr + 0x190#64 + 0x30#64) .full s.uc.dk) ∗
    PolyDecoderOwn block (ptr + 0x1e0#64) .full s.receiving_ct1 ∗
    ptsToU64 (ptr + 0x190#64 + 0x48#64) .full s.uc.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_polyEncoder_ne2 block s.sending_ek ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun He => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs400, hne2, hrec400⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (AuthenticatorOwn block (ptr + 0x190#64) .full s.uc.auth ∗
     SpqrByteVecOwn block (ptr + 0x190#64 + 0x30#64) .full s.uc.dk) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ PolyDecoderOwn block (ptr + 0x1e0#64) .full s.receiving_ct1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen_dec) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400d => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs400d, hrecd⟩ => ?_
  let bsAll := bs400 ++ (bs72 ++ (leBytes64 s.uc.epoch ++ bs400d))
  have hsplit : ∀ p : BitVec 64, ptsTo p .full bsAll =
      (ptsTo p .full bs400 ∗ ptsTo (p + 0x190#64) .full bs72 ∗
        ptsToU64 (p + 0x190#64 + 0x48#64) .full s.uc.epoch ∗
        ptsTo (p + 0x1e0#64) .full bs400d) := fun p => by
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs400, hbs72, hbs400d]),
        ptsTo_append (by simp [hbs72, hbs400d]), ptsTo_append (by simp [hbs400d])]
    have h400 : BitVec.ofNat 64 bs400.length = 0x190#64 := by rw [hbs400]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    have h8 : BitVec.ofNat 64 (leBytes64 s.uc.epoch).length = 8#64 := by simp
    rw [h400, h72, h8]
    have hoff : p + 0x190#64 + 0x48#64 + 8#64 = p + 0x1e0#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hoff]; rfl
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs400 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0, ← VDec.IR.word64OfBytesLE_readSlice bs400 0]
    congr 1; simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs400.length)]
  have hwEp : word64OfBytesLE bsAll 472 = s.uc.epoch := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 472]
    have htk : AtomSep.Pure.readSlice bsAll 472 8 = leBytes64 s.uc.epoch := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 472 - bs400.length = 72 by omega,
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 72 - bs72.length = 0 by omega, List.drop_zero]
      exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (He ∗ H72 ∗ Hd))
  refine pure_sepConj_intro_left ⟨by simp [bsAll, hbs400, hbs72, hbs400d],
      by rw [hw0]; exact hne2, hwEp, fun dst hdst => ?_⟩ ?_
  · rw [hsplit dst]; refine pure_sepConj_intro_left hdst ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left (add_ofNat_bound (ptr := dst) (n1 := 0x190) (n2 := 0x50) (by omega))
        Entails.rfl)))
    have hr1 := hrec400 dst (by omega)
    have hr2 := hrec72 (dst + 0x190#64) (add_ofNat_bound (ptr := dst) (n1 := 0x190) (n2 := 72) (by omega))
    have hr3 := hrecd (dst + 0x1e0#64) (add_ofNat_bound (ptr := dst) (n1 := 0x1e0) (n2 := 400) (by omega))
    sep_rw [hr1, hr2, hr3]; sep_perm
  · rw [hsplit ptr]; sep_perm

/-! ## 2. Arm 2 (`HeaderSent`, `blk 22`) -/

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

/-- Shared `blk 163` epilogue packer for returning `.ok { key := none, state := .headerSent hs }`. -/
private theorem headerSent_epilogue_same
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : VDec.IR.AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s hs : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail physAfter slotsAfter : Nat)
    (bs : List (BitVec 8)) (H Frame : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hbs : bs.length = 880)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAfter)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAfter)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs ∗ H ⊢ ChunkedHeaderSentOwn m.Block dst .full hs))
    (hframe : Frame ⊢
      ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.headerSent s)
      (.ok { key := none, state := .headerSent hs }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 163
      [.i64 outPtr, .i64 (word64OfBytesLE bs 496), .i64 (word64OfBytesLE bs 16),
       .i64 (BitVec.zeroExtend 64 4#32), .i64 (word64OfBytesLE bs 0), .i64 (word64OfBytesLE bs 24),
       .v128 (word128OfBytesLE bs 32), .i64 (word64OfBytesLE bs 48),
       .v128 (word128OfBytesLE bs 56), .v128 (word128OfBytesLE bs 80),
       .i64 (word64OfBytesLE bs 96), .v128 (word128OfBytesLE bs 104),
       .i64 (word64OfBytesLE bs 120),
       .v128 (word128OfBytesLE bs 128), .v128 (word128OfBytesLE bs 144),
       .v128 (word128OfBytesLE bs 160), .v128 (word128OfBytesLE bs 176),
       .v128 (word128OfBytesLE bs 192), .v128 (word128OfBytesLE bs 208),
       .v128 (word128OfBytesLE bs 224), .v128 (word128OfBytesLE bs 240),
       .i64 (outPtr + 0x108#64),
       .v128 (word128OfBytesLE bs 256), .v128 (word128OfBytesLE bs 272),
       .v128 (word128OfBytesLE bs 288), .v128 (word128OfBytesLE bs 304),
       .v128 (word128OfBytesLE bs 320), .v128 (word128OfBytesLE bs 336),
       .v128 (word128OfBytesLE bs 352), .v128 (word128OfBytesLE bs 368),
       .v128 (word128OfBytesLE bs 384), .v128 (word128OfBytesLE bs 400),
       .v128 (word128OfBytesLE bs 416), .v128 (word128OfBytesLE bs 432),
       .i64 (word64OfBytesLE bs 464), .i64 (word64OfBytesLE bs 472),
       .i64 18446744073709551615#64]
      (ptsToUninit outPtr 960 ∗ H ∗ Frame ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs 456) ∗
        ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs 72) ∗
        ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs 448) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs 8) ∗
        ptsToUninit (ab 0 + 432#64) 16 ∗ ptsToUninit (ab 0 + 448#64) 32 ∗
        ptsToUninit (ab 0 + 480#64) 8 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
        ptsTo (ab 0 + 496#64) .full (bs.drop 504) ∗
        ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full (leBytes128 (word128OfBytesLE bs 480)) ∗
        ptsToUninit (ab 0 + 896#64) 3168) := by
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_materialize_uninit (ab 0 + 448#64) b448 hb448
  ir_materialize_uninit (ab 0 + 480#64) b480 hb480
  ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
  ir_sep_apply hframe
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE bs 456) (word64OfBytesLE bs 72)
      (word64OfBytesLE bs 448) (word64OfBytesLE bs 8) (word64OfBytesLE b480 0)
      (b496 := bs.drop 504) (b880 := leBytes128 (word128OfBytesLE bs 480))
      (.headerSent s) (.ok { key := none, state := .headerSent hs })
      H (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 (by simp [hbs]) (by simp)
      hpa hsa ?_)
  · simp only [BitVec.ofNat_eq_ofNat]; sep_cancel
  · refine pack_epilogue_result_none m.Block outPtr 4#64 880 (.headerSent hs) _ bs b432 H
      (word64OfBytesLE bs 472) hout_bnd (epilogueStateBytes_length hb448 (by simp [hbs]) (by simp))
      (by omega) hbs hb432 ?_ ?_
    · have h0 := epilogueStateBytes_take888_off 4#64 (word64OfBytesLE b480 0) bs b448 0 (by omega)
      simpa only [epilogueSliceBytes, Nat.zero_add, List.drop_zero,
        List.take_of_length_le (by omega : bs.length ≤ 880),
        List.take_of_length_le (by simp [hbs] : (bs.drop 504).length ≤ 376),
        BitVec.reduceZeroExtend] using h0
    · intro tail htail
      dsimp only [StatesOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
      have h888 : BitVec.ofNat 64 (8 + 880) = 0x378#64 := by decide
      rw [h888]
      sep_rw [hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 880) (by omega))]
      sep_cancel

/-- Sub-block proof for `HeaderSent` `recv_ct1_chunk = .ok (.stillReceiving hs)` (`blk 131 → 70 → 163`). -/
private theorem headerSent_stillReceiving_ok
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : VDec.IR.AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s hs : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail physAfter slotsAfter : Nat)
    (bs880' : List (BitVec 8)) (H880' : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hbs880'_len : bs880'.length = 880)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAfter)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAfter)
    (h880'_rec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs880' ∗ H880' ⊢ ChunkedHeaderSentOwn m.Block dst .full hs)) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.headerSent s)
      (.ok { key := none, state := .headerSent hs }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail
      131 [.i64 (word64OfBytesLE bs880' 0), .i64 outPtr]
      (ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 928 ∗ H880' ∗
        MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal ∗
        ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 0 + 400#64) 32 ∗
        ptsToUninit (ab 0 + 432#64) 464 ∗ ptsTo (ab 0 + 896#64) .full bs880' ∗
        ptsToUninit (ab 0 + 1776#64) 880 ∗ ptsToUninit (ab 0 + 2656#64) 1408) := by
  ir_enter; ir_steps_all
  have hsplit' := ptsTo_take_drop_eq (ab 0 + 896#64) .full bs880' 504 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit'
  ir_sep_rw [hsplit']
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
  ir_memcpy_uninit (bs880'.drop 504), (by simp [hbs880'_len]),
    (hab_ab_bnd hab 496 376 (by omega)), (hab_ab_bnd hab 1400 376 (by omega))
  ir_steps_all; ir_enter; ir_steps_all
  conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_alloca_reclaim (ab 0) 400
    [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     16, 16, 16]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [504, 376, 880, 1408]
  refine VDec.IR.IRReaches.conseq ?_
    (headerSent_epilogue_same deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
      s hs msg physAvail slotsAvail physAfter slotsAfter bs880' H880'
      (ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
      hout_bnd hbs880'_len hpa hsa h880'_rec Entails.rfl)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel

/-- Sub-block proof for `HeaderSent` `recv_ct1_chunk = .ok (.done ct1r)` (`blk 85 → 87 → 70 → 163`). -/
private theorem headerSent_done_ok
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : VDec.IR.AllocaBaseOk [4064] ab)
    (x23 outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (ct1r : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physAvail - statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAfter)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAfter) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.headerSent s)
      (.ok { key := none, state := .ct1Received ct1r }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail
      85 [.i64 x23, .i64 outPtr]
      (ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 928 ∗
        MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal ∗
        ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 0 + 400#64) 32 ∗
        ptsToUninit (ab 0 + 432#64) 464 ∗ ptsToU64 (ab 0 + 896#64) .full 2#64 ∗
        ChunkedCt1ReceivedOwn m.Block (ab 0 + 904#64) .full ct1r ∗
        ptsToUninit (ab 0 + 1408#64) 368 ∗ ptsToUninit (ab 0 + 1776#64) 880 ∗
        ptsToUninit (ab 0 + 2656#64) 1408) := by
  dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  ir_pure_left _; ir_pure_left _
  have hopen496 := relocatable_chunkedCt1Received_prefix m.Block ct1r (ab 0 + 904#64)
    (hab_ab_bnd hab 904 496 (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496 ⊢
  ir_sep_apply hopen496
  ir_exists bs496; ir_exists H496; ir_pure_left ⟨hbs496_len, h496_rec⟩
  ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
  ir_enter; ir_steps_all; ir_steps
  refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
  ir_enter; ir_steps_all; ir_enter; ir_steps_all
  conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [8, 496, 8, 368, 880, 1120, 16, 272]
  ir_prep_epilogue448 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496
  ir_sep_apply (logFilterOff_repack pl dqLog logVal hlog_le)
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE bs496 456) (word64OfBytesLE bs496 72)
      (word64OfBytesLE bs496 448) (word64OfBytesLE bs496 8) (word64OfBytesLE b480 0)
      (b880 := leBytes128 (word128OfBytesLE bs496 480))
      (.headerSent s) (.ok { key := none, state := .ct1Received ct1r })
      H496 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 (by simp)
      hpa hsa ?_)
  · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat,
      AtomSep.Pure.word128OfBytesLE_leBytes128]
    sep_cancel
  · refine pack_epilogue_result_none m.Block outPtr 5#64 504 (.ct1Received ct1r) _
      (bs496 ++ leBytes64 ct1r.uc.epoch) b432 H496 (word64OfBytesLE bs496 472) hout_bnd
      (epilogueStateBytes_length hb448 hb496 (by simp))
      (by omega) (by simp [hbs496_len]) hb432 ?_ ?_
    · have h0 := epilogueStateBytes_take512_split 5#64 ct1r.uc.epoch
        (word64OfBytesLE b480 0) bs496 b448 b496 0 (by omega)
      simpa only [epilogueSliceBytes, Nat.zero_add, List.drop_zero,
        List.take_of_length_le (by omega : bs496.length ≤ 496),
        BitVec.reduceZeroExtend] using h0
    · intro tail htail
      dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
      have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
      have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
      rw [h512, ptsTo_append (by simp [hbs496_len]), h496_bv]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left
          (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))
          Entails.rfl)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
        (sepConj_mono_right _ (pure_sepConj_intro_left
          (add_ofNat_bound (ptr := outPtr + 8#64) (n1 := 0x190) (n2 := 0x68)
            (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
          Entails.rfl))))
      have hrec := h496_rec (outPtr + 8#64)
        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 496) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec ⊢
      sep_rw [hrec]; sep_cancel

/-- Sub-block proof for `HeaderSent` `msg.payload = .ct1 c` (`blk 84 → 131/85`). -/
private theorem headerSent_blk84_ct1
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : VDec.IR.AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
    (physAvail slotsAvail : Nat)
    (bs880 tail40 p0 p1 : List (BitVec 8)) (H880 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (hwf : StatesWf (.headerSent s))
    (hphys : statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAvail)
    (heq : msg.epoch = s.uc.epoch) (hpay : msg.payload = .ct1 c)
    (hnp : !(States.recv K (.headerSent s) msg).isPanic = true)
    (hbs880_len : bs880.length = 880) (htail40 : tail40.length = 40)
    (hp0 : p0.length = 1) (hp1 : p1.length = 4)
    (h880_rec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs880 ∗ H880 ⊢ ChunkedHeaderSentOwn m.Block dst .full s)) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.headerSent s)
      (States.recv K (.headerSent s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail
      84 [.i64 (selfPtr + 8#64), .i64 msgPtr, .i64 msg.epoch, .i64 outPtr]
      (ptsToUninit outPtr 960 ∗
        ptsToU64 selfPtr .full 4#64 ∗ ptsTo (selfPtr + 8#64) .full bs880 ∗
        ptsTo (selfPtr + 0x378#64) .full tail40 ∗ H880 ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
        ptsToUninit (ab 0) 4064) := by
  have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hrecv_unfold : States.recv K (.headerSent s) msg =
      match s.recv_ct1_chunk msg.epoch c with
      | .error e => .error (.panic e)
      | .ok (.stillReceiving s') => .ok { key := none, state := .headerSent s' }
      | .ok (.done s') => .ok { key := none, state := .ct1Received s' } := by
    unfold States.recv
    dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch]
    simp only [hgt_f, hlt_f, hpay, ↓reduceIte, StatesResult.ofPanic, Bind.bind, Except.bind]
    cases s.recv_ct1_chunk msg.epoch c with
    | error _ => rfl
    | ok r => cases r <;> rfl
  rw [hrecv_unfold] at hnp ⊢
  cases hres : s.recv_ct1_chunk msg.epoch c with
  | error err =>
    simp [hres, StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
  | ok res =>
    ir_enter
    ir_alloca_split (ab 0) [400, 32, 464, 880, 880, 1408]
    ir_memcpy_uninit bs880, (by simp [hbs880_len]), (hab_ab_bnd hab 1776 880 (by omega)),
      (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 880) (by omega))
    ir_steps
    ir_sep_apply (h880_rec (ab 0 + 1776#64) (hab_ab_bnd hab 1776 880 (by omega)))
    ir_call (abiCallSpec 4 0 (headerSentRecvCt1ChunkSpec F m.Heap m.Block
        (ab 0 + 896#64) (ab 0 + 1776#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
        physAvail slotsAvail (contracts.hdrSentPN s) (contracts.hdrSentSlN s)
        contracts.hdrSentSN))
    rotate_left 1
    · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res,
        physAvail, slotsAvail, rfl⟩
    · simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf] at hphys hslots hwf
      exact ⟨rfl, rfl, rfl, rfl, hres, hwf,
        hab_ab_al8 hab 896 (by decide) (by omega), hab_ab_bnd hab 896 0x370 (by omega),
        hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 0x370 (by omega),
        add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), by omega, by omega⟩
    ir_exists physAfter; ir_exists slotsAfter; ir_pure_left ⟨hpa, hsa⟩
    have hpa' : physAvail - statesRecvPhysNeed deps contracts (.headerSent s) ≤ physAfter := by
      simp only [statesRecvPhysNeed]; omega
    have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.headerSent s) ≤ slotsAfter := by
      simp only [statesRecvSlotsNeed]; omega
    have hmsg_close := messageOwn_close_chunk msgPtr dqMsg msg 5#8 c p0 p1 hmsg_bnd hp0 hp1
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpay, rfl⟩))))
    cases res with
    | stillReceiving hs =>
      dsimp only [HeaderSentRecvCt1OutOwn]; ir_pure_left _
      ir_sep_apply (open_chunkedHeaderSentOwn m.Block hs (ab 0 + 896#64))
      ir_exists bs880'; ir_exists H880'
      ir_pure_left ⟨hbs880'_len, hne2', _hep', h880'_rec⟩
      ir_steps_all
      have hne2_flag : Arm64.ConditionHolds .NE
          (AtomSep.subPState (word64OfBytesLE bs880' 0) 2#64) = true := by
        simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte,
          Bool.not_eq_true', beq_eq_false_iff_ne]
        intro h; apply hne2'; apply BitVec.eq_of_toNat_eq
        have h1 := congrArg BitVec.toNat h; simp at h1 ⊢; omega
      refine ⟨fun _ => ?_, fun h => absurd hne2_flag (by rw [h]; decide)⟩
      ir_alloca_reclaim selfPtr 928 [8, 880, 40]
      ir_sep_apply hmsg_close
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.ofNat_eq_ofNat]; sep_cancel)
        (headerSent_stillReceiving_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog
          logVal s hs msg physAvail slotsAvail physAfter slotsAfter bs880' H880'
          hout_bnd hbs880'_len hpa' hsa' h880'_rec)
    | done ct1r =>
      dsimp only [HeaderSentRecvCt1OutOwn]
      ir_exists tail368; ir_pure_left ⟨_, htail368⟩
      ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_alloca_reclaim (ab 0 + 1408#64) 368 [368]
      ir_alloca_reclaim selfPtr 928 [8, 880, 40]
      ir_sep_apply hmsg_close
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel)
        (headerSent_done_ok deps contracts ab hab _ outPtr selfPtr msgPtr dqMsg dqLog logVal
          s ct1r msg physAvail slotsAvail physAfter slotsAfter hout_bnd hpa' hsa')

/-- Shared `blk 116` / `blk 113` unchanged return (`→ blk 117 → blk 163`). -/
private theorem headerSent_blk116_113_ok
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : VDec.IR.AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs880 tail40 : List (BitVec 8)) (H880 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hbs880_len : bs880.length = 880) (htail40 : tail40.length = 40)
    (hepoch_self : word64OfBytesLE bs880 472 = s.uc.epoch)
    (h880_rec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs880 ∗ H880 ⊢ ChunkedHeaderSentOwn m.Block dst .full s))
    (bid : Nat) (hbid : bid = 116 ∨ bid = 113)
    (hr : States.recv K (.headerSent s) msg = .ok { key := none, state := .headerSent s }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.headerSent s)
      (States.recv K (.headerSent s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail bid
      [.i64 selfPtr, .i64 (word64OfBytesLE bs880 496), .i64 (word64OfBytesLE bs880 16),
       .i64 (word64OfBytesLE bs880 0), .i64 (word64OfBytesLE bs880 48),
       .i64 (word64OfBytesLE bs880 24), .i64 (word64OfBytesLE bs880 96),
       .v128 (word128OfBytesLE bs880 144), .v128 (word128OfBytesLE bs880 128),
       .v128 (word128OfBytesLE bs880 104), .v128 (word128OfBytesLE bs880 80),
       .v128 (word128OfBytesLE bs880 56), .v128 (word128OfBytesLE bs880 32),
       .v128 (word128OfBytesLE bs880 160), .v128 (word128OfBytesLE bs880 384),
       .v128 (word128OfBytesLE bs880 352), .v128 (word128OfBytesLE bs880 320),
       .v128 (word128OfBytesLE bs880 336), .v128 (word128OfBytesLE bs880 176),
       .v128 (word128OfBytesLE bs880 288), .v128 (word128OfBytesLE bs880 256),
       .v128 (word128OfBytesLE bs880 272), .v128 (word128OfBytesLE bs880 240),
       .v128 (word128OfBytesLE bs880 224), .v128 (word128OfBytesLE bs880 208),
       .v128 (word128OfBytesLE bs880 192), .v128 (word128OfBytesLE bs880 304),
       .v128 (word128OfBytesLE bs880 368), .v128 (word128OfBytesLE bs880 400),
       .v128 (word128OfBytesLE bs880 416), .i64 outPtr,
       .i64 (word64OfBytesLE bs880 464), .i64 s.uc.epoch]
      (ptsToUninit outPtr 960 ∗
        ptsToU64 selfPtr .full 4#64 ∗ ptsTo (selfPtr + 8#64) .full bs880 ∗
        ptsTo (selfPtr + 0x378#64) .full tail40 ∗ H880 ∗
        MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE bs880 120) ∗
        ptsToUninit (ab 0 + 16#64) 368 ∗
        ptsTo (ab 0 + 384#64) .full (leBytes128 (word128OfBytesLE bs880 432)) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs880 456) ∗
        ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs880 72) ∗
        ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs880 448) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs880 8) ∗
        ptsToUninit (ab 0 + 432#64) 3632) := by
  rw [hr]
  have hsplit := ptsTo_take_drop_eq (selfPtr + 8#64) .full bs880 504 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit
  have he163 := headerSent_epilogue_same deps contracts ab hab outPtr selfPtr msgPtr
    dqMsg dqLog logVal s s msg physAvail slotsAvail physAvail slotsAvail bs880 H880
    (ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
      m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
    hout_bnd hbs880_len (Nat.sub_le _ _) (Nat.sub_le _ _) h880_rec Entails.rfl
  rw [hepoch_self] at he163
  rcases hbid with rfl | rfl <;>
  · ir_enter; ir_steps_all
    ir_sep_rw [hsplit]
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
    ir_memcpy_uninit (bs880.drop 504), (by simp [hbs880_len]),
      (hab_ab_bnd hab 496 376 (by omega)),
      (add_ofNat_bound (ptr := selfPtr) (n1 := 512) (n2 := 376) (by omega))
    ir_steps_all; ir_enter; ir_steps_all
    conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, hepoch_self]
    ir_alloca_reclaim (ab 0) 400
      [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
       16, 16, 16, 16]
    ir_alloca_reclaim selfPtr 928 [8, 504, 376, 40]
    refine VDec.IR.IRReaches.conseq ?_ he163
    simp only [BitVec.ofNat_eq_ofNat]; sep_cancel

end

/-- Arm 2 (`HeaderSent`): `States::recv` via VDec (`blk 22`). -/
theorem arm_headerSent_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.headerSent s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerSent s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerSent s))
        (statesRecvSlotsNeed deps contracts (.headerSent s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn]
  ir_exists tail40; ir_pure_left ⟨_, htail40⟩
  ir_sep_apply (open_chunkedHeaderSentOwn m.Block s (selfPtr + 8#64))
  ir_exists bs880; ir_exists H880
  ir_pure_left ⟨hbs880_len, _hne2_self, hepoch_self, h880_rec⟩
  -- `blk 0`: jump-table dispatch tag `4` → index `2` → `137` → `blk 22`
  ir_statesRecv_dispatch deps, contracts, pl, 2, 137#64
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  -- `blk 22`: step directly against flat `bs880`
  ir_enter; ir_steps_all
  rw [hepoch_self]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    by_cases hct1 : ∃ c, msg.payload = .ct1 c
    · rcases hct1 with ⟨c, hpay⟩
      rw [hpay]
      dsimp only [MessagePayloadOwn]
      ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_alloca_reclaim (ab 0) 4064 [8, 8, 368, 16, 8, 8, 8, 8, 3632]
      exact VDec.IR.IRReaches.conseq
        (by
          simp only [BitVec.ofNat_eq_ofNat]
          sep_rw [ptsTo_discarded_elim]; sep_cancel)
        (headerSent_blk84_ct1 deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg c physAvail slotsAvail bs880 tail40 p0 p1 H880 hout_bnd hself_bnd hmsg_bnd
          hwf hphys hslots heq hpay hnp hbs880_len htail40 hp0 hp1 h880_rec)
    · have hne_ct1 : ∀ c, msg.payload ≠ .ct1 c := fun c h => hct1 ⟨c, h⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 5#8)
        (by cases h : msg.payload <;> simp_all))
      ir_exists tag; ir_exists Rmsg; ir_pure_left ⟨htag5, hclose_msg⟩
      ir_enter; ir_steps
      have hne5 := subPState_u8_ne_true tag 5#8 htag5
      simp only [BitVec.reduceZeroExtend] at hne5
      refine ⟨fun _ => ?_, fun h => absurd hne5 (by rw [h]; decide)⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_same : States.recv K (.headerSent s) msg =
          .ok { key := none, state := .headerSent s } := by
        cases h : msg.payload <;>
          simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch]
      exact VDec.IR.IRReaches.conseq
        (by
          simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
          sep_rw [hclose_msg, ptsTo_discarded_elim]; sep_cancel)
        (headerSent_blk116_113_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs880 tail40 H880 hout_bnd hself_bnd hbs880_len htail40
          hepoch_self h880_rec 116 (Or.inl rfl) hrecv_same)
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 23`
    have hrepack_msg := messageOwn_of_split msgPtr dqMsg msg hmsg_bnd
    by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply hrepack_msg
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      have hrecv_same : States.recv K (.headerSent s) msg =
          .ok { key := none, state := .headerSent s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch,
          hgt_f, hlt]
      exact VDec.IR.IRReaches.conseq
        (by
          simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
          sep_rw [ptsTo_discarded_elim]; sep_cancel)
        (headerSent_blk116_113_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs880 tail40 H880 hout_bnd hself_bnd hbs880_len htail40
          hepoch_self h880_rec 113 (Or.inr rfl) hrecv_same)
    · have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply hrepack_msg
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hrecv_err : States.recv K (.headerSent s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch, hgt]
      rw [hrecv_err]
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      ir_alloca_reclaim (ab 0) 4064 [8, 8, 368, 16, 8, 8, 8, 8, 3632]
      ir_alloca_reclaim selfPtr 8 [8]
      ir_alloca_reclaim (selfPtr + 888#64) 40 [40]
      ir_sep_apply (h880_rec (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 880) (by omega)))
      ir_steps
      have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      ir_call (abiCallSpec 1 0
        (dropGlueSpec m.Heap (selfPtr + 8#64) 0x370
          (ChunkedHeaderSentOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropHeaderSentSN))
      rotate_left 1
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x370) (by omega)⟩
      intro rv; dsimp only [VDec.Lift.abiCallPost, dropGlueSpec]
      cases rv with
      | nil =>
        change ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗
          ptsToUninit (selfPtr + 8#64) 0x370 ∗ m.Heap physAfter slotsAvail) ∗ _) ⊢ _
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜physAvail ≤ physAfter⌝ ∗ _)
          (pure_sepConj_elim_left fun hpa => ?_)
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine Entails.trans ?_
          (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
        have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
        rw [h4]
        sep_rw [herr_pack, ptsToUninit_reclaim_self928 selfPtr (sz := 880) (tail := 40) rfl,
          ptsTo_discarded_elim]
        sep_cancel
      | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmHeaderSent
