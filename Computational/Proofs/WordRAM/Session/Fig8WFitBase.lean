/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fig8RedsInst appears in exported theorems
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import dummyFig8SmRed appears in exported theorems
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sharedWF_f8, sharedWF_fs, sessionClassesAbs, and Fig8Slice types appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit appears in exported theorems
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Shared Base for Semantic `DslRedWFit` across Figure 8 Reductions

Provides:
- `fig8QIn`, width headroom lemmas, and `sharedWF_f8` constructors (`.tr`/`.ch`/`.dl`/`.ij`/`.cr`).
- Unified budget-indexed pathwise postcondition `AllWFPathsB` (specializing to unbudgeted
  `AllWFPaths` at `none`, budgeted `AllWFPathsQ c` at `some c`, and `AllWFPathsG useQ c`).
- Unified `compilePureAuxRed_allWFPathsB` and Group-A `fig8RedsInst_{privRedB,challSim}_dslRedWFit`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (AllGameQueriesFit BitCodec Fits OracleRangeCodec RAMWidthOK RAMWordWindow
  natToBits)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD (RatchetReceiverState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessage
  SignalMessageProtoCodec macLength maxForwardJumps signalWireCodec)
open CryptoGames.LibsignalSM (Fig8Adv lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (MirrorBoundInv RecvResult challSimProg handlerImpl_simHandleC_ch_none
  handlerImpl_simHandleC_ch_some handlerImpl_simHandleC_cr handlerImpl_simHandleC_dl_trunc
  handlerImpl_simHandleC_ij_trunc handlerImpl_simHandleC_tr mirrorBoundInv_accept_take
  mirrorBoundInv_afterCorr mirrorBoundInv_record mirrorDec mirrorEnc mirrorEnc_mirrorDec
  privRedBProg simInitC_eval)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (Bytes)
open CryptoVerification.E2E (ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (Fig8G sessionRAMTimeMax)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PlainT SMTag Sig Ty atomicSig
  ckaStV fig8CtV fig8SmCodec fig8SmIface fig8StV fsRecvStV fsSendStV handlerImpl lctV
  lpubT lpubV smRrEnc wireSaltCtV)
open Computational.Proofs.ReductionDsl.Fig8Atomic (boolToParty_partyToBool fig8CtOfV_fig8CtV
  lpubOfV_lpubV)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed guardRed_pos mapEnvAux mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  callAdaptR_eval compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic fig8AdaptQ_eval_sm
  fig8AdaptR_eval_sm fig8RedsInst fig8SplitIn_eval smOpMacro_eval smPureAuxBundle
  smPureAuxBundle_query_eval smPureAuxBundle_samp_eval smToFig8Adapters toDenSM)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_option_none_len encode_option_some_len encode_party_len encode_plain_len encode_prod_len
  encode_salt32_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsBack fig8OfQ fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8EqualPubChall
  fig8QueryFit_imp_allGameQueriesFit sessQueryMaxF8 sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessionClassesAbs sharedWF_f8 sharedWF_f8_dflt)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit allGameQueries_and)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)

namespace Computational.Proofs.WordRAM.Session.Fig8WFitBase

/-! ## 1. Fixed `Fig8G` Input Query Guard `fig8QIn`, Width Headroom, and `sharedWF_f8` Helpers -/

/-- Fixed per-query input predicate extracted from `(sessionClassesAbs Pt ℓ w n q).f8`. -/
@[expose] def fig8QIn (Pt : Type) [BitCodec Pt] [Zero Pt] (ℓ w n : ℕ)
    (t : (Fig8G Pt ℓ).Domain) : Prop :=
  (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n ∧
    fig8EqualPubChall t ∧
    natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
    natFieldsFit 60 (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t

theorem allGameQueriesFit_eq_allGameQueries {ι α : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] (B : ℕ) (oa : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit B oa =
      AllGameQueries (fun t : G.Domain => (BitCodec.encode t).length ≤ B) oa :=
  rfl

/-- Every `Fig8Adv` in `(sessionClassesAbs Pt ℓ w n q).f8` satisfies `AllGameQueries (fig8QIn ...)`. -/
theorem sessionClassesAbs_f8_allGameQueries {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n q : ℕ} :
    ∀ Z : Fig8Adv Pt ℓ, (sessionClassesAbs Pt ℓ w n q).f8 Z →
      AllGameQueries (fig8QIn Pt ℓ w n) Z := by
  intro Z ⟨⟨_, hNatW⟩, hFit0, hEqPub, hNat60⟩
  have hFit := fig8QueryFit_imp_allGameQueriesFit hFit0
  rw [allGameQueriesFit_eq_allGameQueries] at hFit
  exact allGameQueries_and hFit (allGameQueries_and hEqPub (allGameQueries_and hNatW hNat60))

/-- Every `Fig8Adv` in `(sessionClassesAbs Pt ℓ w n q).f8` makes at most `q` game queries. -/
theorem sessionClassesAbs_f8_isQueryBoundP {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n q : ℕ} :
    ∀ Z : Fig8Adv Pt ℓ, (sessionClassesAbs Pt ℓ w n q).f8 Z →
      IsQueryBoundP Z (fun qy => qy.isRight = true) q := by
  intro Z ⟨⟨hq, _⟩, _⟩
  exact hq.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢

section WidthAndCodecBounds

theorem two_pow_60_lt_of_ramWordWindow {w : ℕ} (hWin : RAMWordWindow w) :
    2 ^ 60 < 2 ^ w :=
  Nat.pow_lt_pow_right (by decide) (by have := hWin.1; omega)

theorem fig8AnsCap_cr_lt_two_pow {ℓ w n qep q : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    2 ^ 28 * (q + 2) < 2 ^ w := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have h1 : 2 ^ 28 * (q + 2) ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN maxForwardJumps
    have hsq : 3 * (q + 2) ≤ (q + 3) ^ 2 := by nlinarith
    nlinarith
  have h2 : ratchetCostBudgetN (q + 2) (qep + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax MainSecurity.ramTime MainSecurity.ramTimeK; omega
  omega

theorem fig8AnsCap_lt_two_pow {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (g : SMTag) :
    fig8AnsCap ℓ q n g < 2 ^ w := by
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw1 : 1 ≤ 1024 * w := by have := hWin.1; omega
  cases g with
  | cr => exact fig8AnsCap_cr_lt_two_pow hW
  | tr | ch | dl | ij =>
      exact lt_of_le_of_lt (by unfold fig8AnsCap sessQueryMaxSlot; nlinarith) hSlot

theorem natToBits_length_le : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by omega
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, h => by
      unfold natToBits; simp only [List.length_cons]
      exact Nat.succ_le_succ (natToBits_length_le k ((m + 1) / 2)
        (by rw [Nat.pow_succ] at h; omega))

theorem encode_nat_len_le_124_of_lt_two_pow_60 {x : ℕ} (hx : x < 2 ^ 60) :
    (BitCodec.encode x).length ≤ 124 := by
  rw [encode_nat_length_eq]; have := natToBits_length_le 60 x hx; omega

theorem lPubOf_protoSignalCodec_encode_le {ct : LibsignalCiphertextWithSalt32}
    {pub : LibsignalMsgPublicPart} (h : lPubOf protoSignalCodec ct = some pub) :
    (BitCodec.encode pub).length ≤ 9 * ct.1.1.length + 291 := by
  unfold lPubOf signalWireCodec at h; dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨hdr, body⟩, hparse, rfl⟩ := h
  rcases htf : SignalMessage.tryFrom protoSignalCodec (ct.1.1 ++ List.replicate macLength 0) with
      _ | sm <;> rw [htf] at hparse
  · simp at hparse
  · simp only [Option.some.injEq, Prod.mk.injEq] at hparse
    obtain ⟨rfl, rfl⟩ := hparse
    unfold SignalMessage.tryFrom at htf
    simp only [bind, Except.bind] at htf; split_ifs at htf
    rcases hdec : protoSignalCodec.decode
        (((ct.1.1 ++ List.replicate macLength 0).take
          ((ct.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1) with
        _ | pm <;> rw [hdec] at htf; · simp at htf
    dsimp only at htf
    rcases hrk : pm.ratchetKey with _ | rk <;> rw [hrk] at htf; · simp at htf
    dsimp only at htf
    rcases hpk : PublicKey.deserialize rk with _ | srk <;> rw [hpk] at htf; · simp at htf
    dsimp only at htf
    rcases hctr : pm.counter with _ | ctr <;> rw [hctr] at htf; · simp at htf
    dsimp only at htf
    rcases hct : pm.ciphertext with _ | ctext <;> rw [hct] at htf; · simp at htf
    simp only [pure, Except.pure, Except.ok.injEq] at htf; subst htf
    have hcons := Computational.Proofs.WordRAM.Session.Fig8ProtoLen.protoSignal_decode_sum_le _ hdec
    have hslice : (((ct.1.1 ++ List.replicate macLength 0).take
        ((ct.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1).length ≤
        ct.1.1.length := by simp [macLength]
    dsimp only [Computational.Proofs.WordRAM.Session.Fig8ProtoLen.protoPayloadSum] at hcons
    dsimp only [SignalMessage.header]
    change (BitCodec.encode (pm.previousCounter.getD 0, pm.pqRatchet.getD [], ct.2, pm.addresses)).length ≤ _
    rw [encode_prod_len, encode_prod_len, encode_prod_len]; dsimp only
    rw [encode_bitvec_len, encode_bv8_list_len, encode_salt32_len]
    have hpq : (pm.pqRatchet.getD []).length =
        Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen pm.pqRatchet := by
      cases pm.pqRatchet <;> rfl
    have haddr : (BitCodec.encode pm.addresses).length ≤
        2 + 9 * Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen pm.addresses := by
      rcases pm.addresses with _ | ad
      · simp [BitCodec.encode, Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen]
      · simp [encode_option_some_len, encode_bv8_list_len,
          Computational.Proofs.WordRAM.Session.Fig8ProtoLen.optBytesLen]; omega
    omega

private theorem fig8C_ser_len_le {Pt : Type} [BitCodec Pt] (P : Party) (c : Fig8C Pt) :
    9 * c.2.2.1.1.length ≤ (BitCodec.encode (P, c)).length := by
  rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len,
    encode_prod_len]; dsimp only; rw [encode_bv8_list_len]; omega

theorem fig8QIn_dl_bounds {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {c : Fig8C Pt} (hq : fig8QIn Pt ℓ w n (.inl (.inl (.inr (P, c))))) :
    c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  obtain ⟨hlen, _, _, h60⟩ := hq
  dsimp only [natFieldsFit, fig8SmCodec, fig8CtV, lctV, Ty.NatLeavesFit] at h60
  have hser := fig8C_ser_len_le P c
  rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len] at hlen
  exact ⟨h60.2.1.1, h60.2.2.1, by omega⟩

theorem fig8QIn_ij_bounds {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {c : Fig8C Pt} (hq : fig8QIn Pt ℓ w n (.inl (.inr (P, c)))) :
    c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ 9 * c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n := by
  obtain ⟨hlen, _, _, h60⟩ := hq
  dsimp only [natFieldsFit, fig8SmCodec, fig8CtV, lctV, Ty.NatLeavesFit] at h60
  have hser := fig8C_ser_len_le P c
  rw [encode_sum_inl_len, encode_sum_inr_len] at hlen
  exact ⟨h60.2.1.1, h60.2.2.1, by omega⟩

theorem fig8QIn_tr_msg_len {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (hq : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inl (P, pm, r)))))) :
    (BitCodec.encode pm).length ≤ sessQueryMaxF8 ℓ n := by
  have hlen := hq.1
  rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len,
    encode_prod_len (p := (P, pm, r)), encode_prod_len (p := (pm, r))] at hlen
  dsimp only at hlen; omega

theorem fig8QIn_ch_msg_len {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (hq : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) :
    (BitCodec.encode m₀).length ≤ sessQueryMaxF8 ℓ n ∧
      (BitCodec.encode m₁).length ≤ sessQueryMaxF8 ℓ n ∧ m₀.1 = m₁.1 := by
  obtain ⟨hlen, heq, _, _⟩ := hq
  rw [encode_sum_inl_len, encode_sum_inl_len, encode_sum_inl_len, encode_sum_inr_len,
    encode_prod_len (p := (P, m₀, m₁, r)), encode_prod_len (p := (m₀, m₁, r)),
    encode_prod_len (p := (m₁, r))] at hlen
  dsimp only at hlen; exact ⟨by omega, by omega, heq⟩

theorem encode_lBlank_len {ℓ : ℕ} (pm : LibsignalMsgPublicPart × Plain ℓ) :
    (BitCodec.encode (lBlank ℓ pm)).length = (BitCodec.encode pm).length := by
  dsimp only [lBlank]
  rw [encode_prod_len, encode_prod_len, encode_plain_len, encode_plain_len]

end WidthAndCodecBounds

section SharedWFHelpers

theorem elem_encode_le_list_encode {α : Type} [BitCodec α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → (BitCodec.encode x).length ≤ (BitCodec.encode xs).length
  | _ :: _, _, .head _ => by
      change _ ≤ (true :: (BitCodec.encode _ ++ _)).length
      simp only [List.length_cons, List.length_append]; omega
  | y :: rest, x, .tail _ hmem => by
      have ih := elem_encode_le_list_encode hmem
      change _ ≤ (BitCodec.encode rest).length at ih
      change _ ≤ (true :: (BitCodec.encode y ++ BitCodec.encode rest)).length
      simp only [List.length_cons, List.length_append]; omega

theorem skippedKeys_len_le_encode (sk : List (ℕ × BitVec 256)) :
    sk.length ≤ (BitCodec.encode sk).length := by
  induction sk with
  | nil => simp [BitCodec.encode]
  | cons kv rest ih =>
      change (rest.length + 1) ≤ (true :: (BitCodec.encode kv ++ BitCodec.encode rest)).length
      simp only [List.length_cons, List.length_append]; omega

theorem encode_skippedKeys_len_le :
    ∀ (sk : List (ℕ × BitVec 256)), (∀ kv ∈ sk, kv.1 < 2 ^ 60) →
      (BitCodec.encode sk).length ≤ 1 + 381 * sk.length
  | [], _ => by change [false].length ≤ _; simp
  | (idx, mk) :: rest, h => by
      have hidx : (BitCodec.encode idx).length ≤ 124 :=
        encode_nat_len_le_124_of_lt_two_pow_60 (h (idx, mk) List.mem_cons_self)
      have ih := encode_skippedKeys_len_le rest fun kv hkv => h kv (List.mem_cons_of_mem _ hkv)
      change (true :: (BitCodec.encode (idx, mk) ++ BitCodec.encode rest)).length ≤
        1 + 381 * (rest.length + 1)
      simp only [List.length_cons, List.length_append]
      rw [encode_prod_len (p := (idx, mk))]; dsimp only; rw [encode_bitvec_len]; omega

theorem encode_skippedKeys_len_lower :
    ∀ (sk : List (ℕ × BitVec 256)), 258 * sk.length ≤ (BitCodec.encode sk).length
  | [] => by simp [BitCodec.encode]
  | (idx, mk) :: rest => by
      have ih := encode_skippedKeys_len_lower rest
      change 258 * (rest.length + 1) ≤
        (true :: (BitCodec.encode (idx, mk) ++ BitCodec.encode rest)).length
      simp only [List.length_cons, List.length_append]
      rw [encode_prod_len (p := (idx, mk))]; dsimp only
      rw [encode_nat_length_eq, encode_bitvec_len]; omega

@[expose] def vrSkippedSum (tc : ℕ)
    (vr : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))) : ℕ :=
  ((List.range (tc + 1)).map fun ep =>
    match vr ep with | none => 0 | some rs => rs.skippedKeys.length).sum

theorem vrSkippedSum_succ_of_none {tc : ℕ}
    {vr : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hnone : vr (tc + 1) = none) : vrSkippedSum (tc + 1) vr = vrSkippedSum tc vr := by
  unfold vrSkippedSum
  rw [List.range_succ, List.map_append, List.sum_append]; simp [hnone]

theorem encode_vrList_len_le :
    ∀ (idxs : List ℕ) (vr : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))),
      (∀ ep ∈ idxs, ∀ rs, vr ep = some rs →
        rs.lastIndex < 2 ^ 60 ∧ ∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 60) →
      (BitCodec.encode (idxs.map vr)).length ≤
        1 + 383 * idxs.length +
          381 * (idxs.map fun ep =>
            match vr ep with | none => 0 | some rs => rs.skippedKeys.length).sum
  | [], _, _ => by change [false].length ≤ _; simp
  | ep :: rest, vr, h => by
      have ih := encode_vrList_len_le rest vr fun e he => h e (List.mem_cons_of_mem _ he)
      change (true :: (BitCodec.encode (vr ep) ++ BitCodec.encode (rest.map vr))).length ≤ _
      simp only [List.length_cons, List.length_append, List.map_cons, List.sum_cons]
      rcases hvr : vr ep with _ | rs
      · rw [encode_option_none_len]; omega
      · obtain ⟨hlast, hsk⟩ := h ep List.mem_cons_self rs hvr
        have hl := encode_nat_len_le_124_of_lt_two_pow_60 hlast
        have hs := encode_skippedKeys_len_le rs.skippedKeys hsk
        rw [encode_option_some_len]
        have hrs0 : BitCodec.encode rs = BitCodec.encode (rs.chainKey, rs.lastIndex, rs.skippedKeys) := rfl
        rw [hrs0, encode_prod_len, encode_prod_len]; dsimp only; rw [encode_bitvec_len]; omega

theorem mk_hcr {Pt : Type} {ℓ : ℕ} (t : (Fig8G Pt ℓ).Domain) (y : (Fig8G Pt ℓ).Range t)
    (h : ∀ P s (ht : t = .inr P), ht ▸ y = some s → ∀ k > s.tcur, s.vR k = none) :
    (match t, y with | .inr _, some s => ∀ k > s.tcur, s.vR k = none | _, _ => True) := by
  rcases t with _ | P
  · trivial
  · rcases y with _ | s
    · trivial
    · exact h P s rfl rfl

theorem fig8Range_eqRec_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {t₁ t₂ : (Fig8G Pt ℓ).Domain} (h : t₁ = t₂) (y : (Fig8G Pt ℓ).Range t₁) :
    HEq (Eq.rec (motive := fun q _ => (Fig8G Pt ℓ).Range q) y h) y := by
  cases h; exact HEq.rfl

theorem fig8AnsBack_tr_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    {x : ((fig8SmIface ℓ Pt).dom .tr).denote}
    (h : ((.inl (.inl (.inl (.inl (P, pm, r))))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .tr x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inl (.inl (.inl (P, pm, r)))))) :
    fig8AnsBack ℓ Pt .tr x (h ▸ res) = Option.map fig8CtV res :=
  congrArg (Option.map fig8CtV) (eq_of_heq (fig8Range_eqRec_eq h res))

theorem fig8AnsBack_ch_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    {x : ((fig8SmIface ℓ Pt).dom .ch).denote}
    (h : ((.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .ch x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) :
    fig8AnsBack ℓ Pt .ch x (h ▸ res) = Option.map fig8CtV res :=
  congrArg (Option.map fig8CtV) (eq_of_heq (fig8Range_eqRec_eq h res))

theorem fig8AnsBack_dl_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {c : Fig8C Pt} {x : ((fig8SmIface ℓ Pt).dom .dl).denote}
    (h : ((.inl (.inl (.inr (P, c)))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .dl x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inl (.inr (P, c))))) :
    fig8AnsBack ℓ Pt .dl x (h ▸ res) =
      Option.map (smRrEnc (msgT := .prod lpubT PlainT) fun (pub, m) => (lpubV pub, m)) res :=
  congrArg _ (eq_of_heq (fig8Range_eqRec_eq h res))

theorem fig8AnsBack_ij_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {c : Fig8C Pt} {x : ((fig8SmIface ℓ Pt).dom .ij).denote}
    (h : ((.inl (.inr (P, c))) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .ij x)
    (res : (Fig8G Pt ℓ).Range (.inl (.inr (P, c)))) :
    fig8AnsBack ℓ Pt .ij x (h ▸ res) =
      Option.map (smRrEnc (msgT := .prod lpubT PlainT) fun (pub, m) => (lpubV pub, m)) res :=
  congrArg _ (eq_of_heq (fig8Range_eqRec_eq h res))

theorem fig8AnsBack_cr_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {P : Party} {x : ((fig8SmIface ℓ Pt).dom .cr).denote}
    (h : ((.inr P) : (Fig8G Pt ℓ).Domain) = fig8ToQ ℓ Pt .cr x)
    (res : (Fig8G Pt ℓ).Range (.inr P)) :
    fig8AnsBack ℓ Pt .cr x (h ▸ res) = Option.map fig8StV res :=
  congrArg (Option.map fig8StV) (eq_of_heq (fig8Range_eqRec_eq h res))

theorem sharedWF_f8_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    sharedWF_f8 Pt ℓ w n q t default := by
  rcases t with (((_ | _) | _) | _) | _ <;> exact sharedWF_f8_dflt ℓ w n q _

private theorem sharedWF_f8_ch_of_optCt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {P₂ : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ}
    {r₂ : Option (BitVec 256)} {res : Option (Fig8C Pt)}
    (hvf : ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ch) (Option.map fig8CtV res))
    (hlen : (BitCodec.encode res).length ≤ fig8AnsCap ℓ q n .ch)
    (hnl : NatLeavesLt (2 ^ 60) ((fig8SmIface ℓ Pt).cod .ch) (Option.map fig8CtV res)) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P₂, m₀, m₁, r₂))))) res :=
  ⟨fun g x hEq => (by cases g with | ch => rwa [fig8AnsBack_ch_eq hEq res] | _ => cases hEq),
   hlen, trivial,
   fun g x hEq => (by cases g with | ch => rwa [fig8AnsBack_ch_eq hEq res] | _ => cases hEq)⟩

theorem sharedWF_f8_ch_of_tr {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {P₁ P₂ : Party} {pm m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ}
    {r₁ r₂ : Option (BitVec 256)} {res : Option (Fig8C Pt)}
    (h : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P₁, pm, r₁))))) res) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P₂, m₀, m₁, r₂))))) res :=
  let hxEq : (.inl (.inl (.inl (.inl (P₁, pm, r₁)))) : (Fig8G Pt ℓ).Domain) =
      fig8ToQ ℓ Pt .tr (ReductionDsl.partyToBool P₁, ((lpubV pm.1, pm.2), r₁)) := by
    dsimp only [fig8ToQ, fig8SmIface]; rw [boolToParty_partyToBool, lpubOfV_lpubV]
  sharedWF_f8_ch_of_optCt (fig8AnsBack_tr_eq hxEq res ▸ h.1 .tr _ hxEq)
    (by simpa [fig8OfQ, fig8AnsCap, OracleRangeCodec.codec] using h.2.1)
    (fig8AnsBack_tr_eq hxEq res ▸ h.2.2.2 .tr _ hxEq)

theorem sharedWF_f8_ch_of_ch {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {P₁ P₂ : Party} {m₀ m₁ m₀' m₁' : LibsignalMsgPublicPart × Plain ℓ}
    {r₁ r₂ : Option (BitVec 256)} {res : Option (Fig8C Pt)}
    (h : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P₁, m₀, m₁, r₁))))) res) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P₂, m₀', m₁', r₂))))) res :=
  let hxEq : (.inl (.inl (.inl (.inr (P₁, m₀, m₁, r₁)))) : (Fig8G Pt ℓ).Domain) =
      fig8ToQ ℓ Pt .ch (ReductionDsl.partyToBool P₁, (lpubV m₀.1, m₀.2), (lpubV m₁.1, m₁.2), r₁) := by
    dsimp only [fig8ToQ, fig8SmIface]; rw [boolToParty_partyToBool, lpubOfV_lpubV, lpubOfV_lpubV]
  sharedWF_f8_ch_of_optCt (fig8AnsBack_ch_eq hxEq res ▸ h.1 .ch _ hxEq)
    (by simpa [fig8OfQ, fig8AnsCap, OracleRangeCodec.codec] using h.2.1)
    (fig8AnsBack_ch_eq hxEq res ▸ h.2.2.2 .ch _ hxEq)

private theorem rejected_len_le {ℓ q n : ℕ} (g : SMTag) :
    (BitCodec.encode (some (none : Option (ℕ × ℕ × Option (LibsignalMsgPublicPart × Plain ℓ))))).length ≤
      fig8AnsCap ℓ q n g := by
  rw [encode_option_some_len, encode_option_none_len]; cases g <;> dsimp only [fig8AnsCap] <;> omega

private theorem accepted_natLeaves {Pt : Type} [SampleableType Pt] {ℓ t' i' : ℕ}
    {m? : Option (LibsignalMsgPublicPart × Plain ℓ)} (ht' : t' < 2 ^ 60) (hi' : i' < 2 ^ 60) :
    NatLeavesLt (2 ^ 60) ((fig8SmIface ℓ Pt).cod .dl)
      (Option.map (smRrEnc (msgT := .prod lpubT PlainT) fun (pub, m) => (lpubV pub, m))
        (some (RecvResult.accepted t' i' m?))) := by
  dsimp only [Option.map, smRrEnc, NatLeavesLt]; refine ⟨ht', hi', ?_⟩
  rcases m? with _ | ⟨pub, _⟩ <;>
    [trivial; exact ⟨⟨trivial, trivial, trivial, by dsimp only [lpubV]; cases pub.addrs <;> trivial⟩, trivial⟩]

section SharedWFF8Ctors

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include qep hPtFixed hWin hℓ hW

theorem sharedWF_f8_of_len_and_nats
    (t : (Fig8G Pt ℓ).Domain) (y : (Fig8G Pt ℓ).Range t)
    (hlen : ((OracleRangeCodec.codec (G := Fig8G Pt ℓ) t).encode y).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
    (hcr : ∀ P s (ht : t = .inr P), ht ▸ y = some s → ∀ k > s.tcur, s.vR k = none)
    (hnl : ∀ g x (h : t = fig8ToQ ℓ Pt g x),
      NatLeavesLt (2 ^ 60) ((fig8SmIface ℓ Pt).cod g) (fig8AnsBack ℓ Pt g x (h ▸ y))) :
    sharedWF_f8 Pt ℓ w n q t y := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  have h2_64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have h2_60 : 2 ^ 60 < 2 ^ w := two_pow_60_lt_of_ramWordWindow hWin
  have hSmallFits : ∀ m : ℕ, m ≤ 8 * 10 ^ 6 → Fits w m := fun m hm => by
    unfold Fits; have : 8 * 10 ^ 6 < 2 ^ 64 := by decide
    omega
  have hCapLt : ((OracleRangeCodec.codec (G := Fig8G Pt ℓ) t).encode y).length < 2 ^ w :=
    lt_of_le_of_lt hlen (fig8AnsCap_lt_two_pow hWin hℓ hW _)
  have hcrM := mk_hcr t y hcr
  refine ⟨fun g x h => ?_, hlen, hcrM, hnl⟩
  have hnl_g := hnl g x h; subst h
  cases g with
  | tr | ch =>
      rcases y with _ | ⟨⟨ep, T?⟩, idx, ⟨ser, tag⟩, salt⟩
      · trivial
      · dsimp only [fig8SmIface, fig8AnsBack, fig8CtV, lctV, wireSaltCtV, NatLeavesLt,
          ValFitsW, aEnc] at hnl_g ⊢
        have hSerFit : Fits w (BitCodec.encode ser).length := by
          change (BitCodec.encode ser).length < 2 ^ w
          change (BitCodec.encode (some ((ep, T?), (idx, ((ser, tag), salt))))).length < 2 ^ w at hCapLt
          rw [encode_option_some_len, encode_prod_len, encode_prod_len, encode_prod_len,
            encode_prod_len, encode_prod_len] at hCapLt
          dsimp only at hCapLt; omega
        refine ⟨⟨lt_trans hnl_g.1.1 h2_60, ?_⟩, lt_trans hnl_g.2.1 h2_60, ⟨hSerFit, ?_⟩, ?_⟩
        · rcases T? with _ | pt
          · trivial
          · change (BitCodec.encode pt).length < 2 ^ w
            rw [hkPt pt]; exact hSmallFits kPt (by omega)
        · change (BitCodec.encode tag).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 64 (by omega)
        · change (BitCodec.encode _).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
  | dl | ij =>
      rcases y with _ | (_ | ⟨t', i', m?⟩)
      · trivial
      · trivial
      · dsimp only [fig8SmIface, fig8AnsBack, smRrEnc, NatLeavesLt, ValFitsW, aEnc] at hnl_g ⊢
        refine ⟨lt_trans hnl_g.1 h2_60, lt_trans hnl_g.2.1 h2_60, ?_⟩
        rcases m? with _ | ⟨⟨pn, pqmsg, salt, addrs⟩, plain⟩
        · trivial
        · let pub0 : LibsignalMsgPublicPart := ⟨pn, pqmsg, salt, addrs⟩
          change (BitCodec.encode (some (RecvResult.accepted t' i'
            (some (pub0, plain))))).length < 2 ^ w at hCapLt
          rw [encode_option_some_len] at hCapLt
          have hrr : BitCodec.encode (RecvResult.accepted t' i' (some (pub0, plain))) =
              BitCodec.encode (some (t', i', some (pub0, plain))) := rfl
          rw [hrr, encode_option_some_len, encode_prod_len, encode_prod_len,
            encode_option_some_len, encode_prod_len] at hCapLt
          dsimp only at hCapLt
          have hpubeq : (BitCodec.encode pub0).length =
              32 + (BitCodec.encode pqmsg).length + 256 + (BitCodec.encode addrs).length := by
            change (BitCodec.encode (pn, pqmsg, salt, addrs)).length = _
            rw [encode_prod_len, encode_prod_len, encode_prod_len]
            dsimp only; rw [encode_bitvec_len, encode_salt32_len]; omega
          rw [hpubeq] at hCapLt
          dsimp only [pub0, lpubV, ValFitsW, aEnc]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · change (BitCodec.encode pn).length < 2 ^ w
            rw [encode_bitvec_len]; exact hSmallFits 32 (by omega)
          · change (BitCodec.encode pqmsg).length < 2 ^ w; omega
          · change (BitCodec.encode _).length < 2 ^ w
            rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
          · rcases addrs with _ | ad
            · trivial
            · rw [encode_option_some_len] at hCapLt
              change (BitCodec.encode ad).length < 2 ^ w; omega
          · change (BitCodec.encode plain).length < 2 ^ w
            rw [encode_plain_len]; exact hSmallFits (8 * ℓ) (by omega)
  | cr =>
      rcases y with _ | s
      · trivial
      · dsimp only [fig8ToQ, fig8SmIface] at hcrM
        dsimp only [fig8SmIface, fig8AnsBack, Option.map, NatLeavesLt, ValFitsW, aEnc] at hnl_g ⊢
        unfold fig8StV at hnl_g ⊢
        dsimp only [NatLeavesLt, ValFitsW, aEnc] at hnl_g ⊢
        obtain ⟨_, _, hvs, hvr, _, _, htcur⟩ := hnl_g
        have hbv256 : ∀ v : BitVec 256, Fits w (BitCodec.encode v).length := fun v => by
          change (BitCodec.encode v).length < 2 ^ w
          rw [encode_bitvec_len]; exact hSmallFits 256 (by omega)
        refine ⟨trivial, hbv256 s.root, ?_, ?_, ?_, ?_, lt_trans htcur h2_60⟩
        · rcases hvs_opt : s.vS with _ | ss
          · trivial
          · rw [hvs_opt] at hvs
            dsimp only [Option.map, fsSendStV, NatLeavesLt, ValFitsW, aEnc] at hvs ⊢
            exact ⟨hbv256 ss.chainKey, lt_trans hvs.2 h2_60⟩
        · intro idx _
          by_cases hle : idx ≤ s.tcur
          · have hvr_i := hvr idx
            rcases hri : s.vR idx with _ | rs
            · trivial
            · rw [hri] at hvr_i
              dsimp only [Option.map, fsRecvStV, NatLeavesLt, ValFitsW, aEnc] at hvr_i ⊢
              have hmem : some rs ∈ (List.range (s.tcur + 1)).map s.vR := by
                rw [List.mem_map]; exact ⟨idx, List.mem_range.mpr (by omega), hri⟩
              have helen := elem_encode_le_list_encode hmem
              change (BitCodec.encode (some s)).length < 2 ^ w at hCapLt
              rw [encode_option_some_len] at hCapLt
              have hs_enc : BitCodec.encode s =
                  BitCodec.encode (s.id, s.root, s.vS,
                    (List.range (s.tcur + 1)).map s.vR, s.γ, s.curCkaMsg, s.tcur) := rfl
              rw [hs_enc, encode_prod_len, encode_prod_len, encode_prod_len,
                encode_prod_len] at hCapLt
              dsimp only at hCapLt
              have hrslen : (BitCodec.encode (some rs)).length =
                  1 + 256 + (BitCodec.encode rs.lastIndex).length +
                    (BitCodec.encode rs.skippedKeys).length := by
                rw [encode_option_some_len]
                have hrs0 : BitCodec.encode rs =
                    BitCodec.encode (rs.chainKey, rs.lastIndex, rs.skippedKeys) := rfl
                rw [hrs0, encode_prod_len, encode_prod_len]
                dsimp only; rw [encode_bitvec_len]; omega
              have hsk := skippedKeys_len_le_encode rs.skippedKeys
              refine ⟨hbv256 rs.chainKey, lt_trans hvr_i.2.1 h2_60, ?_, ?_⟩
              · change rs.skippedKeys.length < 2 ^ w; omega
              · intro kv hkv
                have hkv60 := hvr_i.2.2 kv hkv
                exact ⟨lt_trans hkv60.1 h2_60, hbv256 kv.2⟩
          · rw [hcrM idx (by omega)]; trivial
        · rcases s.γ with pt | bv
          · dsimp only [ckaStV, ValFitsW, aEnc]
            change (BitCodec.encode pt).length < 2 ^ w
            rw [hkPt pt]; exact hSmallFits kPt (by omega)
          · dsimp only [ckaStV, ValFitsW, aEnc]; exact hbv256 bv
        · rcases s.curCkaMsg with _ | pt
          · trivial
          · dsimp only [ValFitsW, aEnc]
            change (BitCodec.encode pt).length < 2 ^ w
            rw [hkPt pt]; exact hSmallFits kPt (by omega)

theorem sharedWF_f8_dl_erase_msg {P : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {m' : Option (LibsignalMsgPublicPart × Plain ℓ)}
    (h : sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some (.accepted t' i' m'))) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some (.accepted t' i' none)) := by
  obtain ⟨_, hlen, _, hnl⟩ := h
  have hxEq : (.inl (.inl (.inr (P, c))) : (Fig8G Pt ℓ).Domain) =
      fig8ToQ ℓ Pt .dl (ReductionDsl.partyToBool P, fig8CtV c) := by
    dsimp only [fig8ToQ, fig8SmIface]; rw [boolToParty_partyToBool, fig8CtOfV_fig8CtV]
  have hnl0 := hnl .dl (ReductionDsl.partyToBool P, fig8CtV c) hxEq
  rw [fig8AnsBack_dl_eq hxEq _] at hnl0
  dsimp only [Option.map, smRrEnc, NatLeavesLt] at hnl0
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ ?_
    (fun _ _ ht => by cases ht) (fun g x hEq => ?_)
  · refine le_trans ?_ hlen
    rw [encode_option_some_len, encode_option_some_len]
    have h1 : BitCodec.encode (RecvResult.accepted t' i'
        (none : Option (LibsignalMsgPublicPart × Plain ℓ))) =
        BitCodec.encode (some (t', i', (none : Option (LibsignalMsgPublicPart × Plain ℓ)))) := rfl
    have h2 : BitCodec.encode (RecvResult.accepted t' i' m') =
        BitCodec.encode (some (t', i', m')) := rfl
    rw [h1, h2, encode_option_some_len, encode_option_some_len,
      encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only
    rcases m' with _ | pm
    · omega
    · rw [encode_option_none_len, encode_option_some_len]; omega
  · cases g with
    | dl => rw [fig8AnsBack_dl_eq hEq _]; exact ⟨hnl0.1, hnl0.2.1, trivial⟩
    | _ => cases hEq

theorem sharedWF_f8_tr_some {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ}
    {r : Option (BitVec 256)} {hdr : Header Pt} {idx : ℕ} {ct : LibsignalCiphertextWithSalt32}
    (hhdr : hdr.1 < 2 ^ 60) (hidx : idx < 2 ^ 60)
    (hlen : (BitCodec.encode (some (hdr, (idx, ct)))).length ≤ fig8AnsCap ℓ q n .tr) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P, pm, r))))) (some (hdr, (idx, ct))) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) fun g x hEq => by
      cases g <;> [rw [fig8AnsBack_tr_eq hEq _]; cases hEq; cases hEq; cases hEq; cases hEq]
      rcases hdr with ⟨ep, T?⟩; cases T? <;> exact ⟨⟨hhdr, trivial⟩, hidx, ⟨trivial, trivial⟩, trivial⟩

theorem sharedWF_f8_ch_some {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ}
    {r : Option (BitVec 256)} {hdr : Header Pt} {idx : ℕ} {ct : LibsignalCiphertextWithSalt32}
    (hhdr : hdr.1 < 2 ^ 60) (hidx : idx < 2 ^ 60)
    (hlen : (BitCodec.encode (some (hdr, (idx, ct)))).length ≤ fig8AnsCap ℓ q n .ch) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) (some (hdr, (idx, ct))) := by
  refine sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) fun g x hEq => by
      cases g <;> [cases hEq; rw [fig8AnsBack_ch_eq hEq _]; cases hEq; cases hEq; cases hEq]
      rcases hdr with ⟨ep, T?⟩; cases T? <;> exact ⟨⟨hhdr, trivial⟩, hidx, ⟨trivial, trivial⟩, trivial⟩

theorem sharedWF_f8_dl_rejected (P : Party) (c : Fig8C Pt) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some .rejected) :=
  sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ (rejected_len_le .dl)
    (fun _ _ ht => by cases ht) fun g x hEq => by
      cases g with | dl => rw [fig8AnsBack_dl_eq hEq _]; trivial | _ => cases hEq

theorem sharedWF_f8_ij_rejected (P : Party) (c : Fig8C Pt) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inr (P, c))) (some .rejected) :=
  sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ (rejected_len_le .ij)
    (fun _ _ ht => by cases ht) fun g x hEq => by
      cases g with | ij => rw [fig8AnsBack_ij_eq hEq _]; trivial | _ => cases hEq

theorem sharedWF_f8_dl_accepted {P : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {m? : Option (LibsignalMsgPublicPart × Plain ℓ)} (ht' : t' < 2 ^ 60) (hi' : i' < 2 ^ 60)
    (hlen : (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .dl) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (some (.accepted t' i' m?)) :=
  sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) fun g x hEq => by
      cases g with | dl => rw [fig8AnsBack_dl_eq hEq _]; exact accepted_natLeaves ht' hi' | _ => cases hEq

theorem sharedWF_f8_ij_accepted {P : Party} {c : Fig8C Pt} {t' i' : ℕ}
    {m? : Option (LibsignalMsgPublicPart × Plain ℓ)} (ht' : t' < 2 ^ 60) (hi' : i' < 2 ^ 60)
    (hlen : (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .ij) :
    sharedWF_f8 Pt ℓ w n q (.inl (.inr (P, c))) (some (.accepted t' i' m?)) :=
  sharedWF_f8_of_len_and_nats (qep := qep) hPtFixed hWin hℓ hW _ _ hlen
    (fun _ _ ht => by cases ht) fun g x hEq => by
      cases g with | ij => rw [fig8AnsBack_ij_eq hEq _]; exact accepted_natLeaves ht' hi' | _ => cases hEq

theorem sharedWF_f8_cr_of_skSum {P : Party} {s : Fig8St Pt}
    (htcur_q : s.tcur ≤ q + 1) (htcur_60 : s.tcur < 2 ^ 60)
    (hvs : ∀ ss, s.vS = some ss → ss.lastIndex < 2 ^ 60)
    (hcr : ∀ ep > s.tcur, s.vR ep = none)
    (hvr : ∀ ep rs, s.vR ep = some rs →
      rs.lastIndex < 2 ^ 60 ∧ ∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 60)
    (hskSum : vrSkippedSum s.tcur s.vR ≤ 350000 * (q + 2)) :
    sharedWF_f8 Pt ℓ w n q (.inr P) (some s) := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  refine sharedWF_f8_of_len_and_nats (qep := qep) ⟨kPt, hkPt512, hkPt⟩ hWin hℓ hW (.inr P) (some s)
    ?_ (fun _ s' ht hs' => by cases ht; cases hs'; exact hcr) (fun g x hEq => ?_)
  · change (BitCodec.encode (some s)).length ≤ fig8AnsCap ℓ q n .cr
    rw [encode_option_some_len]
    have hs0 : BitCodec.encode s =
        BitCodec.encode (s.id, s.root, s.vS,
          (List.range (s.tcur + 1)).map s.vR, s.γ, s.curCkaMsg, s.tcur) := rfl
    rw [hs0, encode_prod_len, encode_prod_len, encode_prod_len,
      encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only; rw [encode_party_len, encode_bitvec_len]
    have hvS_len : (BitCodec.encode s.vS).length ≤ 381 := by
      rcases hv : s.vS with _ | ss
      · rw [encode_option_none_len]; omega
      · have hss := encode_nat_len_le_124_of_lt_two_pow_60 (hvs ss hv)
        rw [encode_option_some_len]
        have hss0 : BitCodec.encode ss = BitCodec.encode (ss.chainKey, ss.lastIndex) := rfl
        rw [hss0, encode_prod_len]; dsimp only; rw [encode_bitvec_len]; omega
    have hvR_len : (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR)).length ≤
        1 + 383 * (q + 2) + 381 * (350000 * (q + 2)) := by
      have h1 := encode_vrList_len_le (List.range (s.tcur + 1)) s.vR fun ep _ rs hrs => hvr ep rs hrs
      rw [List.length_range] at h1; unfold vrSkippedSum at hskSum; nlinarith
    have hγ_len : (BitCodec.encode s.γ).length ≤ 513 := by
      rcases s.γ with pt | bv
      · change (BitCodec.encode (Sum.inl pt : Pt ⊕ BitVec 256)).length ≤ 513
        rw [encode_sum_inl_len, hkPt pt]; omega
      · change (BitCodec.encode (Sum.inr bv : Pt ⊕ BitVec 256)).length ≤ 513
        rw [encode_sum_inr_len, encode_bitvec_len]; omega
    have hcur_len : (BitCodec.encode s.curCkaMsg).length ≤ 513 := by
      rcases s.curCkaMsg with _ | pt
      · rw [encode_option_none_len]; omega
      · rw [encode_option_some_len, hkPt pt]; omega
    have htcur_len := encode_nat_len_le_124_of_lt_two_pow_60 htcur_60
    dsimp only [fig8AnsCap]
    have h28 : 134000000 ≤ (2 ^ 28 : ℕ) := by decide
    nlinarith
  · cases g with
    | cr =>
        rw [fig8AnsBack_cr_eq hEq _]
        dsimp only [Option.map, fig8StV, NatLeavesLt]
        refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, htcur_60⟩
        · rcases hv : s.vS with _ | ss
          · trivial
          · exact ⟨trivial, hvs ss hv⟩
        · intro ep
          rcases hre : s.vR ep with _ | rs
          · trivial
          · obtain ⟨hl, hsk⟩ := hvr ep rs hre
            exact ⟨trivial, hl, fun kv hkv => ⟨hsk kv hkv, trivial⟩⟩
        · cases s.γ <;> trivial
        · cases s.curCkaMsg <;> trivial
    | _ => cases hEq

end SharedWFF8Ctors

theorem encode_hdr_ct_short_le {Pt : Type} [BitCodec Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {ℓ : ℕ} {hdr : Header Pt} {idx : ℕ} {ct : LibsignalCiphertextWithSalt32}
    (hhdr : hdr.1 < 2 ^ 60) (hidx : idx < 2 ^ 60)
    (hser : ct.1.1.length ≤ 2 * ℓ + 768) :
    (BitCodec.encode (some (hdr, (idx, ct)))).length ≤ 18 * ℓ + 2 ^ 18 := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  rcases hdr with ⟨ep, T?⟩; rcases ct with ⟨⟨ser, tag⟩, salt⟩
  have hep : (BitCodec.encode ep).length ≤ 124 := encode_nat_len_le_124_of_lt_two_pow_60 hhdr
  have hi : (BitCodec.encode idx).length ≤ 124 := encode_nat_len_le_124_of_lt_two_pow_60 hidx
  have hT : (BitCodec.encode T?).length ≤ 513 := by
    rcases T? with _ | pt
    · rw [encode_option_none_len]; omega
    · rw [encode_option_some_len, hkPt pt]; omega
  rw [encode_option_some_len, encode_prod_len, encode_prod_len, encode_prod_len,
    encode_prod_len, encode_prod_len]
  dsimp only at hser ⊢; rw [encode_bv8_list_len, encode_bitvec_len, encode_salt32_len]; omega

theorem short_ct_le_fig8AnsCap_tr {ℓ q n : ℕ} :
    18 * ℓ + 2 ^ 18 ≤ fig8AnsCap ℓ q n .tr := by dsimp only [fig8AnsCap]; omega

theorem short_ct_le_fig8AnsCap_ch {ℓ q n : ℕ} :
    18 * ℓ + 2 ^ 18 ≤ fig8AnsCap ℓ q n .ch := by dsimp only [fig8AnsCap]; omega

end SharedWFHelpers

/-! ## 2. Unified Pathwise Challenger Fit (`AllWFPathsB`) and `DslRedWFit` Transfer -/

section AllWFPaths

@[expose] def capAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

@[expose] def capLe : Option ℕ → Option ℕ → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

@[expose] def optCap (useQ : Bool) (c : ℕ) : Option ℕ :=
  if useQ then some c else none

theorem capLe_refl (k : Option ℕ) : capLe k k := by cases k <;> simp [capLe]

theorem capAdd_optCap (useQ : Bool) (a b : ℕ) :
    capAdd (optCap useQ a) (optCap useQ b) = optCap useQ (a + b) := by
  cases useQ <;> rfl

/-- Unified pathwise postcondition predicate on `OracleComp (unifSpec + W) α` with optional
challenger-query budget `cap` (`none` = unbounded `AllWFPaths`; `some c` = `AllWFPathsQ c`). -/
@[expose] def AllWFPathsB {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (cap : Option ℕ) (Post : α → Prop)
    (oa : OracleComp (unifSpec + W) α) : Prop :=
  OracleComp.construct (C := fun _ => Option ℕ → Prop)
    (fun a _ => Post a)
    (fun q _ rec k =>
      match q with
      | .inl u => ∀ v : Fin (u + 1), rec v k
      | .inr t =>
        match k with
        | none => ∀ y : W.Range t, WF_W t y → rec y none
        | some 0 => False
        | some (k' + 1) => ∀ y : W.Range t, WF_W t y → rec y (some k'))
    oa cap

abbrev AllWFPaths {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (Post : α → Prop) :
    OracleComp (unifSpec + W) α → Prop :=
  AllWFPathsB WF_W none Post

abbrev AllWFPathsQ {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (c : ℕ) (Post : α → Prop) :
    OracleComp (unifSpec + W) α → Prop :=
  AllWFPathsB WF_W (some c) Post

abbrev AllWFPathsG {ιW α : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (useQ : Bool) (c : ℕ) (Post : α → Prop) :
    OracleComp (unifSpec + W) α → Prop :=
  AllWFPathsB WF_W (optCap useQ c) Post

section AllWFPathsBLemmas
variable {ιW α β : Type} {W : OracleSpec ιW} {WF_W : ∀ t : W.Domain, W.Range t → Prop}

theorem AllWFPathsB.pure {cap : Option ℕ} {Post : α → Prop} {a : α} (ha : Post a) :
    AllWFPathsB WF_W cap Post (Pure.pure a : OracleComp (unifSpec + W) α) := by
  simpa [AllWFPathsB] using ha

theorem AllWFPathsB.mono {k₁ k₂ : Option ℕ} {P Q : α → Prop}
    (hPQ : ∀ a, P a → Q a) (hk : capLe k₁ k₂) {oa : OracleComp (unifSpec + W) α}
    (h : AllWFPathsB WF_W k₁ P oa) : AllWFPathsB WF_W k₂ Q oa := by
  induction oa using OracleComp.inductionOn generalizing k₁ k₂ with
  | pure a => simp only [AllWFPathsB, construct_pure] at h ⊢; exact hPQ a h
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPathsB, construct_query_bind] at h ⊢; exact fun v => ih v hk (h v)
      · rcases k₁ with _ | (_ | c₁) <;> rcases k₂ with _ | (_ | c₂)
        · simp only [AllWFPathsB, construct_query_bind] at h ⊢; exact fun y hy => ih y trivial (h y hy)
        · cases hk
        · cases hk
        · simp only [AllWFPathsB, construct_query_bind] at h
        · simp only [AllWFPathsB, construct_query_bind] at h
        · simp only [AllWFPathsB, construct_query_bind] at h
        · simp only [AllWFPathsB, construct_query_bind] at h ⊢; exact fun y hy => ih y trivial (h y hy)
        · dsimp only [capLe] at hk; omega
        · simp only [AllWFPathsB, construct_query_bind] at h ⊢
          exact fun y hy => ih y (k₁ := some c₁) (k₂ := some c₂) (Nat.le_of_succ_le_succ hk) (h y hy)

theorem AllWFPathsB.to_allWFPaths {k : Option ℕ} {P : α → Prop}
    {oa : OracleComp (unifSpec + W) α} (h : AllWFPathsB WF_W k P oa) :
    AllWFPaths WF_W P oa :=
  h.mono (k₂ := none) (fun _ hx => hx) (by cases k <;> trivial)

theorem AllWFPathsB.bind {k₁ k₂ : Option ℕ} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsB WF_W k₁ P oa) (hf : ∀ a, P a → AllWFPathsB WF_W k₂ Q (f a)) :
    AllWFPathsB WF_W (capAdd k₁ k₂) Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing k₁ with
  | pure a =>
      simp only [AllWFPathsB, construct_pure, pure_bind] at hoa ⊢
      refine (hf a hoa).mono (fun _ hx => hx) ?_
      cases k₁ <;> cases k₂ <;> simp [capAdd, capLe]
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPathsB, bind_assoc, construct_query_bind] at hoa ⊢
        exact fun v => ih v (hoa v)
      · rcases k₁ with _ | (_ | c₁)
        · simp only [AllWFPathsB, bind_assoc, construct_query_bind, capAdd] at hoa ⊢
          exact fun y hy => ih y (hoa y hy)
        · simp only [AllWFPathsB, construct_query_bind] at hoa
        · rcases k₂ with _ | c₂
          · simp only [AllWFPathsB, bind_assoc, construct_query_bind, capAdd] at hoa ⊢
            exact fun y hy => ih y (hoa y hy)
          · simp only [AllWFPathsB, bind_assoc, construct_query_bind, capAdd, Nat.succ_add] at hoa ⊢
            exact fun y hy => ih y (hoa y hy)

theorem AllWFPathsB.map {k : Option ℕ} {P : α → Prop} {Q : β → Prop}
    {f : α → β} {oa : OracleComp (unifSpec + W) α}
    (hoa : AllWFPathsB WF_W k P oa) (hf : ∀ a, P a → Q (f a)) :
    AllWFPathsB WF_W k Q (f <$> oa) := by
  rw [map_eq_bind_pure_comp]; dsimp only [Function.comp_def]
  have h := hoa.bind (k₂ := some 0) fun a ha => AllWFPathsB.pure (hf a ha)
  exact h.mono (fun _ hx => hx) (by cases k <;> simp [capAdd, capLe])

theorem AllWFPathsB.liftM_probComp (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    {k : Option ℕ} {Post : α → Prop} (p : ProbComp α) (hp : ∀ a ∈ support p, Post a) :
    AllWFPathsB WF_W k Post (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp only [liftM_pure]; exact AllWFPathsB.pure (hp a (by simp))
  | query_bind n mx ih =>
      simp only [liftM_bind]
      change AllWFPathsB WF_W k Post
        (liftM (OracleSpec.query (spec := unifSpec + W) (.inl n)) >>= fun u => liftM (mx u))
      rw [AllWFPathsB, construct_query_bind]
      intro v; refine ih v fun a ha => hp a ?_
      rw [mem_support_bind_iff]; exact ⟨v, by simp, ha⟩

theorem AllWFPathsB.query_inr (WF_W : ∀ t : W.Domain, W.Range t → Prop) (t : W.Domain) :
    AllWFPathsB WF_W (some 1) (WF_W t)
      (liftM ((unifSpec + W).query (.inr t)) : OracleComp (unifSpec + W) (W.Range t)) := by
  rw [← bind_pure (liftM ((unifSpec + W).query (.inr t)))]
  change AllWFPathsB WF_W (some 1) (WF_W t)
    (liftM (OracleSpec.query (spec := unifSpec + W) (.inr t)) >>= Pure.pure)
  rw [AllWFPathsB, construct_query_bind]
  intro y hy; simpa [construct_pure] using hy

theorem AllWFPathsB.of_querySubsumes {k : Option ℕ} {Post : α → Prop}
    {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (hsub : QuerySubsumes oa₁ oa₂) (h₂ : AllWFPathsB WF_W k Post oa₂) :
    AllWFPathsB WF_W k Post oa₁ := by
  induction hsub generalizing k with
  | ret _ => exact h₂
  | coin_l n k₁ oa₂ _ ih => rw [AllWFPathsB, construct_query_bind]; exact fun u => ih u h₂
  | coin_r oa₁ n k₂ u _ ih => rw [AllWFPathsB, construct_query_bind] at h₂; exact ih (h₂ u)
  | game q k₁ k₂ _ ih =>
      rcases k with _ | (_ | c')
      · rw [AllWFPathsB, construct_query_bind] at h₂ ⊢; exact fun r hr => ih r (h₂ r hr)
      · rw [AllWFPathsB, construct_query_bind] at h₂; exact h₂.elim
      · rw [AllWFPathsB, construct_query_bind] at h₂ ⊢; exact fun r hr => ih r (h₂ r hr)

theorem AllWFPathsB.true_trivial (oa : OracleComp (unifSpec + W) α) :
    AllWFPaths (fun _ _ => True) (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind qy _ ih =>
      rcases qy with u | t <;>
        (simp only [AllWFPaths, AllWFPathsB, construct_query_bind];
         first | exact fun v => ih v | exact fun y _ => ih y)

theorem AllWFPathsB.support_of_zero {oa : OracleComp (unifSpec + W) α}
    (h : AllWFPathsQ WF_W 0 (fun _ => True) oa) :
    AllWFPathsQ WF_W 0 (fun y => y ∈ support oa) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact AllWFPathsB.pure (by simp)
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [AllWFPathsQ, AllWFPathsB, construct_query_bind] at h ⊢
        exact fun v => (ih v (h v)).mono
          (fun y hy => (mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hy⟩) le_rfl
      · simp only [AllWFPathsQ, AllWFPathsB, construct_query_bind] at h

theorem AllWFPathsB.support_simulateQ {σ : Type} {Post : α → Prop}
    {oa : OracleComp (unifSpec + W) α} (hoa : AllWFPaths WF_W Post oa)
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv) {s : σ} (hs : Inv s) :
    ∀ q ∈ support ((simulateQ impl oa).run s), Post q.1 ∧ Inv q.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
      simp only [AllWFPaths, AllWFPathsB, construct_pure] at hoa
      intro q hq
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq
      subst hq; exact ⟨hoa, hs⟩
  | query_bind qy mx ih =>
      rcases qy with u | t
      · simp only [AllWFPaths, AllWFPathsB, construct_query_bind] at hoa
        intro q hq; rw [run_simulateQ_query_bind, mem_support_bind_iff] at hq
        obtain ⟨⟨v, s₁⟩, hv, hq⟩ := hq
        exact ih v (hoa v) (hFit.coin_inv u s hs (v, s₁) hv) q hq
      · simp only [AllWFPaths, AllWFPathsB, construct_query_bind] at hoa
        intro q hq; rw [run_simulateQ_query_bind, mem_support_bind_iff] at hq
        obtain ⟨⟨y, s₁⟩, hy, hq⟩ := hq
        obtain ⟨hWFy, hs₁⟩ := hFit.chal_fit t s hs (y, s₁) hy
        exact ih y (hoa y hWFy) hs₁ q hq

end AllWFPathsBLemmas

section AllWFPathsSyntax
variable {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
  {I' : Iface S' (unifSpec + W)} {WF_W : ∀ u, W u → Prop}

theorem allWFPathsB_ret {k : Option ℕ} {Γ' : List (Ty S')} {τ : Ty S'} {P : τ.denote → Prop}
    {e : Expr O' Γ' τ} {ρ : Env Γ'} (h : P (e.eval ρ)) :
    AllWFPathsB WF_W k P ((Comp.ret (I := I') e).eval ρ) :=
  AllWFPathsB.pure h

theorem allWFPathsB_ite {k : Option ℕ} {Γ' : List (Ty S')} {τ : Ty S'} {P : τ.denote → Prop}
    {cond : Expr O' Γ' .bool} {t f : Comp O' I' Γ' τ} {ρ : Env Γ'}
    (ht : cond.eval ρ = true → AllWFPathsB WF_W k P (t.eval ρ))
    (hf : cond.eval ρ = false → AllWFPathsB WF_W k P (f.eval ρ)) :
    AllWFPathsB WF_W k P ((Comp.ite cond t f).eval ρ) := by
  simp only [Comp.eval]; cases hc : cond.eval ρ; exact hf hc; exact ht hc

theorem allWFPathsB_caseOpt {k : Option ℕ} {Γ' : List (Ty S')} {α τ : Ty S'} {P : τ.denote → Prop}
    {scrut : Expr O' Γ' (.opt α)} {onNone : Comp O' I' Γ' τ} {onSome : Comp O' I' (α :: Γ') τ}
    {ρ : Env Γ'}
    (hNone : scrut.eval ρ = none → AllWFPathsB WF_W k P (onNone.eval ρ))
    (hSome : ∀ v, scrut.eval ρ = some v → AllWFPathsB WF_W k P (onSome.eval (.cons v ρ))) :
    AllWFPathsB WF_W k P ((Comp.caseOpt scrut onNone onSome).eval ρ) := by
  simp only [Comp.eval]; cases h : scrut.eval ρ with
  | none => exact hNone h
  | some v => exact hSome v h

theorem allWFPathsB_caseSum {k : Option ℕ} {Γ' : List (Ty S')} {α β τ : Ty S'} {P : τ.denote → Prop}
    {scrut : Expr O' Γ' (.sum α β)}
    {onInl : Comp O' I' (α :: Γ') τ} {onInr : Comp O' I' (β :: Γ') τ} {ρ : Env Γ'}
    (hInl : ∀ a, scrut.eval ρ = .inl a → AllWFPathsB WF_W k P (onInl.eval (.cons a ρ)))
    (hInr : ∀ b, scrut.eval ρ = .inr b → AllWFPathsB WF_W k P (onInr.eval (.cons b ρ))) :
    AllWFPathsB WF_W k P ((Comp.caseSum scrut onInl onInr).eval ρ) := by
  simp only [Comp.eval]; cases h : scrut.eval ρ with
  | inl a => exact hInl a h
  | inr b => exact hInr b h

theorem allWFPathsB_handlerImpl_inr {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S' G}
    {σ : Ty S'} {k : Option ℕ} {t : κ} {P : G t × σ.denote → Prop}
    (h : Comp O' I' [σ, Cd.Q] (.prod Cd.R σ)) (s : σ.denote)
    (hoa : AllWFPathsB WF_W k (fun p => P (Cd.rdec t p.1, p.2))
      (h.eval (.cons s (.cons (Cd.qenc t) .nil)))) :
    AllWFPathsB WF_W k P (((handlerImpl (C := Cd) h) (.inr t)).run s) := by
  dsimp only [handlerImpl]; rw [StateT.run_mk]
  exact (hoa.bind (k₂ := some 0) fun _ hp => AllWFPathsB.pure hp).mono
    (fun _ hx => hx) (by cases k <;> simp [capAdd, capLe])

theorem allWFPathsG_bind {α β : Type} {useQ : Bool} {c₁ c₂ : ℕ} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β}
    (hoa : AllWFPathsG WF_W useQ c₁ P oa) (hf : ∀ a, P a → AllWFPathsG WF_W useQ c₂ Q (f a)) :
    AllWFPathsG WF_W useQ (c₁ + c₂) Q (oa >>= f) := by
  dsimp only [AllWFPathsG]; rw [← capAdd_optCap]; exact hoa.bind hf

theorem liftP_eq_liftM_of_fwdU
    (hIU : ∀ n, I'.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    {α : Type} (p : ProbComp α) :
    I'.liftP p = (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n mx ih =>
      dsimp only [ReductionDsl.Iface.liftP] at ih ⊢
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, liftM_bind, hIU n]
      exact bind_congr ih

private theorem allWFPathsQ_iterM_true {α : Type}
    (step : α → OracleComp (unifSpec + W) α)
    (hstep : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (step a)) :
    ∀ (m : ℕ) (a : α), AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.iterM step m a)
  | 0, _ => AllWFPathsB.pure trivial
  | m + 1, a => (hstep a).bind (k₂ := some 0) fun a' _ => allWFPathsQ_iterM_true step hstep m a'

private theorem allWFPathsQ_findML_true {α : Type}
    (p : α → OracleComp (unifSpec + W) Bool)
    (hp : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (p a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.findML p xs)
  | [] => AllWFPathsB.pure trivial
  | x :: xs => (hp x).bind (k₂ := some 0) fun b _ => by
      cases b; exact allWFPathsQ_findML_true p hp xs; exact AllWFPathsB.pure trivial

private theorem allWFPathsQ_anyML_true {α : Type}
    (p : α → OracleComp (unifSpec + W) Bool)
    (hp : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (p a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.anyML p xs)
  | [] => AllWFPathsB.pure trivial
  | x :: xs => (hp x).bind (k₂ := some 0) fun b _ => by
      cases b; exact allWFPathsQ_anyML_true p hp xs; exact AllWFPathsB.pure trivial

private theorem allWFPathsQ_mapML_true {α β : Type}
    (f : α → OracleComp (unifSpec + W) β)
    (hf : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (f a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.mapML f xs)
  | [] => AllWFPathsB.pure trivial
  | x :: xs => (hf x).bind (k₂ := some 0) fun _ _ =>
      (allWFPathsQ_mapML_true f hf xs).bind (k₂ := some 0) fun _ _ => AllWFPathsB.pure trivial

private theorem allWFPathsQ_consumeFirstML_true {α : Type}
    (p : α → OracleComp (unifSpec + W) Bool) (mk : α → α)
    (hp : ∀ a, AllWFPathsQ WF_W 0 (fun _ => True) (p a)) :
    ∀ xs : List α, AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.consumeFirstML p mk xs)
  | [] => AllWFPathsB.pure trivial
  | x :: xs => (hp x).bind (k₂ := some 0) fun b _ => by
      cases b
      · exact (allWFPathsQ_consumeFirstML_true p mk hp xs).bind (k₂ := some 0) fun _ _ =>
          AllWFPathsB.pure trivial
      · exact AllWFPathsB.pure trivial

private theorem allWFPathsQ_foldML_true {α β : Type}
    (f : α → β → OracleComp (unifSpec + W) β)
    (hf : ∀ a b, AllWFPathsQ WF_W 0 (fun _ => True) (f a b)) :
    ∀ (b : β) (xs : List α), AllWFPathsQ WF_W 0 (fun _ => True) (ReductionDsl.foldML f b xs)
  | _, [] => AllWFPathsB.pure trivial
  | b, x :: xs => (hf x b).bind (k₂ := some 0) fun b' _ => allWFPathsQ_foldML_true f hf b' xs

theorem allWFPathsQ_noQuery_true
    (hIU : ∀ n, I'.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    {Γ' : List (Ty S')} {τ : Ty S'} (c : Comp O' I' Γ' τ)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0 (fun _ => True) (c.eval ρ) := by
  induction c with
  | ret _ => exact AllWFPathsB.pure trivial
  | bind _ _ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq
      exact (ih₁ (by omega) ρ).bind fun x _ => ih₂ (by omega) (.cons x ρ)
  | ite _ _ _ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq; dsimp only [Comp.eval]
      split_ifs; exact ih₁ (by omega) ρ; exact ih₂ (by omega) ρ
  | caseOpt e _ _ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq; dsimp only [Comp.eval]
      cases e.eval ρ with
      | none => exact ih₁ (by omega) ρ
      | some v => exact ih₂ (by omega) (.cons v ρ)
  | caseSum e _ _ ih₁ ih₂ =>
      dsimp only [Comp.queries] at hq; dsimp only [Comp.eval]
      cases e.eval ρ with
      | inl a => exact ih₁ (by omega) (.cons a ρ)
      | inr b => exact ih₂ (by omega) (.cons b ρ)
  | sample _ _ =>
      dsimp only [Comp.eval]; rw [liftP_eq_liftM_of_fwdU hIU]
      exact AllWFPathsB.liftM_probComp WF_W _ fun _ _ => trivial
  | query _ _ => dsimp only [Comp.queries] at hq; omega
  | iter m e body ih =>
      dsimp only [Comp.queries] at hq
      cases m with
      | zero => exact AllWFPathsB.pure trivial
      | succ m' =>
          have hb := (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero m')
          exact allWFPathsQ_iterM_true _ (fun a => ih hb (.cons a ρ)) (m' + 1) (e.eval ρ)
  | findM K _ _ ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero => exact AllWFPathsB.pure trivial
      | succ K' =>
          have hp0 := (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_findML_true _ (fun a => ih hp0 (.cons a ρ)) _
  | anyM K _ _ ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero => exact AllWFPathsB.pure trivial
      | succ K' =>
          have hp0 := (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_anyML_true _ (fun a => ih hp0 (.cons a ρ)) _
  | mapM K _ _ ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero => exact AllWFPathsB.pure trivial
      | succ K' =>
          have hf0 := (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_mapML_true _ (fun a => ih hf0 (.cons a ρ)) _
  | consumeFirstM K _ _ _ ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero => exact AllWFPathsB.pure trivial
      | succ K' =>
          have hp0 := (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_consumeFirstML_true _ _ (fun a => ih hp0 (.cons a ρ)) _
  | foldM K _ z _ ih =>
      dsimp only [Comp.queries] at hq
      cases K with
      | zero => exact AllWFPathsB.pure trivial
      | succ K' =>
          have hf0 := (Nat.mul_eq_zero.mp hq).resolve_left (Nat.succ_ne_zero K')
          exact allWFPathsQ_foldML_true _ (fun a b => ih hf0 (.cons a (.cons b ρ))) (z.eval ρ) _

theorem allWFPathsQ_sample_true
    (hIU : ∀ n, I'.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    {Γ' : List (Ty S')} (s : I'.smp.Samp) (e : Expr O' Γ' (I'.smp.sDom s)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0 (fun _ => True) ((Comp.sample (O := O') (I := I') s e).eval ρ) :=
  allWFPathsQ_noQuery_true hIU WF_W (Comp.sample s e) rfl ρ

end AllWFPathsSyntax

theorem DslRedWFit.of_allWFPaths {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ}
    {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hdflt : ∀ t : G.Domain, WF_G t default) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ sR, InvR (k + 1) sR →
      AllWFPaths WF_W (fun p => WF_G t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run sR)) :
    DslRedWFit WF_W WF_G Q_in qF R :=
  DslRedWFit.of_stateInv hdflt InvR
    (fun hFit _ hs₀ p hp => hInit.support_simulateQ hFit hs₀ p hp)
    (fun hFit k hk t ht sR _ hsR hs q hq => by
      obtain ⟨⟨hAns, hInvR'⟩, hInv'⟩ := (hStep k hk t ht sR hsR).support_simulateQ hFit hs q hq
      exact ⟨hAns, hInvR', hInv'⟩)

theorem dslRedWFit_guardRed_pos {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)}
    {Cd : GameCodec S G}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {cond : Prop} [Decidable cond] (hc : cond)
    {realR : CostedReduction O I G Cd .unit .unit .bool .bool}
    {dfltAIn : Expr O [] .unit} {dfltR : Expr O [] Cd.R} {dfltOut : Expr O [] .bool}
    (h : DslRedWFit WF_W WF_G Q_in qF realR) :
    DslRedWFit WF_W WF_G Q_in qF (guardRed cond realR dfltAIn dfltR dfltOut) := by
  rwa [guardRed_pos hc]

theorem dslRedWFit_dummyFig8SmRed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (ℓ w n q qF : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ιW : Type} {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (Q_in : (Fig8G Pt ℓ).Domain → Prop) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF
      (dummyFig8SmRed ℓ C Dh encPt encT lam I) := by
  refine DslRedWFit.of_allWFPaths (sharedWF_f8_default ℓ w n q) (fun _ _ => True)
    (AllWFPathsB.pure trivial) (fun _ _ t _ _ _ => ?_)
  change AllWFPaths WF_W _ (Pure.pure (((fig8SmCodec ℓ Pt).rdec t (.inl none)), ()))
  refine AllWFPathsB.pure ⟨?_, trivial⟩
  rcases t with (((_ | _) | _) | _) | _ <;> exact sharedWF_f8_dflt ℓ w n q _

/-- Unified `AllWFPathsB` transfer across `compilePureAuxRed M Ad R` (covers both unbudgeted
`DslRedWFit` at `none` and query-budgeted `AllWFPathsQ` at `some cStep`). -/
theorem compilePureAuxRed_allWFPathsB {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I₁ : Iface S₁ (unifSpec + W)} {I₂ : Iface S₂ (unifSpec + W)}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (Ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux₀ : auxT.denote)
    (hSplitIn : Ad.splitIn.eval (.cons () .nil) = ((), aux₀))
    (hOp : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux₀ .nil)) =
        toVal M.fSort toDen (O₁.cod o) (O₁.eval o x))
    (hSamp : ∀ (s : I₁.smp.Samp) (x : (I₁.smp.sDom s).denote),
      QuerySubsumes
        ((M.sampMacro s).eval (.cons (toVal M.fSort toDen (I₁.smp.sDom s) x) (.cons aux₀ .nil)))
        (toVal M.fSort toDen (I₁.smp.sTy s) <$> I₁.liftP (I₁.smp.samp s x)))
    (hQuery : ∀ (g : I₁.Tag) (x : (I₁.dom g).denote),
      QuerySubsumes
        ((M.queryMacro g).eval (.cons (toVal M.fSort toDen (I₁.dom g) x) (.cons aux₀ .nil)))
        (toVal M.fSort toDen (I₁.cod g) <$>
          (I₁.dec g x <$> (liftM (OracleSpec.query (spec := unifSpec + W) (I₁.enc g x)) :
            OracleComp (unifSpec + W) _))))
    (hAdaptQ : ∀ q : G.Domain,
      Ad.adaptQ.eval (.cons (C₂.qenc q) .nil) = toVal M.fSort toDen C₁.Q (C₁.qenc q))
    (hAdaptR : ∀ (q : G.Domain) (r₁ : C₁.R.denote),
      C₂.rdec q (Ad.adaptR.eval (.cons (toVal M.fSort toDen C₁.R r₁) (.cons (C₂.qenc q) .nil))) =
        C₁.rdec q r₁)
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {kInit kStep : Option ℕ}
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPathsB WF_W kInit (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPathsB WF_W kStep (fun p => WF_G t (C₁.rdec t p.1) ∧ InvR k p.2)
        (R.handle.eval (.cons s₁ (.cons (C₁.qenc t) .nil)))) :
    ∃ InvMid : ℕ → (compilePureAuxRed M Ad R).σ.denote → Prop,
      AllWFPathsB WF_W kInit (fun p => InvMid qF p.2)
        ((compilePureAuxRed M Ad R).init.eval (.cons () .nil)) ∧
      ∀ k, k < qF → ∀ t, Q_in t → ∀ sMid : (compilePureAuxRed M Ad R).σ.denote,
        InvMid (k + 1) sMid →
        AllWFPathsB WF_W kStep
          (fun p : C₂.R.denote × (compilePureAuxRed M Ad R).σ.denote =>
            WF_G t (C₂.rdec t p.1) ∧ InvMid k p.2)
          ((compilePureAuxRed M Ad R).handle.eval (.cons sMid (.cons (C₂.qenc t) .nil))) := by
  refine ⟨fun k sMid => ∃ s₁ : R.σ.denote, sMid = (toVal M.fSort toDen R.σ s₁, aux₀) ∧ InvR k s₁,
    ?_, ?_⟩
  · have hInitSub :
        QuerySubsumes ((compilePureAuxRed M Ad R).init.eval (.cons () .nil))
          ((fun (p : (Ty.unit.prod R.σ).denote) =>
            ((), (toVal M.fSort toDen R.σ p.2, aux₀))) <$> R.init.eval (.cons () .nil)) := by
      simp only [compilePureAuxRed, Comp.eval, pure_bind, Expr.eval, Env.get, hSplitIn]
      rw [Comp.wkTop2_eval]
      change QuerySubsumes
        (do let x ← (compilePureAuxComp M R.init).eval (mapEnvAux M.fSort toDen aux₀ (.cons () .nil)); _) _
      rw [map_eq_bind_pure_comp, Function.comp_def]
      refine ((QuerySubsumes.compilePureAuxComp_querySubsumes M toDen aux₀ hOp hSamp hQuery R.init
        (.cons () .nil)).bind fun _ => .refl _).trans ?_
      rw [bind_map_left]; exact QuerySubsumes.of_eq (bind_congr fun _ => rfl)
    exact AllWFPathsB.of_querySubsumes hInitSub (hInit.map fun p hp => ⟨p.2, rfl, hp⟩)
  · intro k hk t ht sMid ⟨s₁, hsMid, hs₁⟩; subst hsMid
    have hStepSub :
        QuerySubsumes
          ((compilePureAuxRed M Ad R).handle.eval
            (.cons (toVal M.fSort toDen R.σ s₁, aux₀) (.cons (C₂.qenc t) .nil)))
          ((fun p : (C₁.R.prod R.σ).denote =>
            (Ad.adaptR.eval (.cons (toVal M.fSort toDen C₁.R p.1) (.cons (C₂.qenc t) .nil)),
              (toVal M.fSort toDen R.σ p.2, aux₀))) <$>
            R.handle.eval (.cons s₁ (.cons (C₁.qenc t) .nil))) := by
      simp only [compilePureAuxRed, Comp.eval, pure_bind, Expr.eval, Env.get]
      have hq' :
          (Expr.wkTop1 Ad.adaptQ).eval
            (Env.cons (C₂.qenc t)
              (Env.cons aux₀
                (Env.cons (t := .prod (mapTy M.fSort R.σ) auxT)
                  (toVal M.fSort toDen R.σ s₁, aux₀) (Env.cons (C₂.qenc t) Env.nil)))) =
            toVal M.fSort toDen C₁.Q (C₁.qenc t) := by
        rw [Expr.wkTop1_eval]; exact hAdaptQ t
      rw [hq', Comp.wkTop3_eval]
      have hm :
          Env.cons (toVal M.fSort toDen R.σ s₁)
            (Env.cons (toVal M.fSort toDen C₁.Q (C₁.qenc t)) (Env.cons aux₀ Env.nil)) =
            mapEnvAux M.fSort toDen aux₀ (.cons s₁ (.cons (C₁.qenc t) .nil)) := rfl
      rw [hm, map_eq_bind_pure_comp, Function.comp_def]
      refine ((QuerySubsumes.compilePureAuxComp_querySubsumes M toDen aux₀ hOp hSamp hQuery R.handle
        (.cons s₁ (.cons (C₁.qenc t) .nil))).bind fun _ => .refl _).trans ?_
      rw [bind_map_left]
      refine QuerySubsumes.of_eq (bind_congr fun p => ?_)
      simp only [toVal]; congr 1; congr 1; rw [callAdaptR_eval]
    refine AllWFPathsB.of_querySubsumes hStepSub
      ((hStep k hk t ht s₁ hs₁).map fun p ⟨hwf, hinv⟩ => ?_)
    dsimp only; rw [hAdaptR t p.1]; exact ⟨hwf, p.2, rfl, hinv⟩

theorem dslRedWFit_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I₁ : Iface S₁ (unifSpec + W)} {I₂ : Iface S₂ (unifSpec + W)}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (Ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux₀ : auxT.denote)
    (hSplitIn : Ad.splitIn.eval (.cons () .nil) = ((), aux₀))
    (hOp : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux₀ .nil)) =
        toVal M.fSort toDen (O₁.cod o) (O₁.eval o x))
    (hSamp : ∀ (s : I₁.smp.Samp) (x : (I₁.smp.sDom s).denote),
      QuerySubsumes
        ((M.sampMacro s).eval (.cons (toVal M.fSort toDen (I₁.smp.sDom s) x) (.cons aux₀ .nil)))
        (toVal M.fSort toDen (I₁.smp.sTy s) <$> I₁.liftP (I₁.smp.samp s x)))
    (hQuery : ∀ (g : I₁.Tag) (x : (I₁.dom g).denote),
      QuerySubsumes
        ((M.queryMacro g).eval (.cons (toVal M.fSort toDen (I₁.dom g) x) (.cons aux₀ .nil)))
        (toVal M.fSort toDen (I₁.cod g) <$>
          (I₁.dec g x <$> (liftM (OracleSpec.query (spec := unifSpec + W) (I₁.enc g x)) :
            OracleComp (unifSpec + W) _))))
    (hAdaptQ : ∀ q : G.Domain,
      Ad.adaptQ.eval (.cons (C₂.qenc q) .nil) = toVal M.fSort toDen C₁.Q (C₁.qenc q))
    (hAdaptR : ∀ (q : G.Domain) (r₁ : C₁.R.denote),
      C₂.rdec q (Ad.adaptR.eval (.cons (toVal M.fSort toDen C₁.R r₁) (.cons (C₂.qenc q) .nil))) =
        C₁.rdec q r₁)
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ}
    (hdflt : ∀ t : G.Domain, WF_G t default) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => WF_G t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W WF_G Q_in qF (compilePureAuxRed M Ad R) := by
  obtain ⟨InvMid, hMidI, hMidS⟩ := compilePureAuxRed_allWFPathsB (kInit := none) (kStep := none)
    M Ad R toDen aux₀ hSplitIn hOp hSamp hQuery hAdaptQ hAdaptR InvR hInit
    (fun k hk t ht s₁ hs₁ => by
      have hs := hStep k hk t ht s₁ hs₁
      dsimp only [CostedReduction.impl, handlerImpl] at hs; rw [StateT.run_mk] at hs
      have hsub : QuerySubsumes
          ((fun p => (C₁.rdec t p.1, p.2)) <$> R.handle.eval (.cons s₁ (.cons (C₁.qenc t) .nil)))
          (R.handle.eval (.cons s₁ (.cons (C₁.qenc t) .nil)) >>= fun p => pure (C₁.rdec t p.1, p.2)) :=
        QuerySubsumes.of_eq (by rw [map_eq_bind_pure_comp]; rfl)
      have hmap := AllWFPathsB.of_querySubsumes hsub hs
      clear hsub hs
      revert hmap
      generalize R.handle.eval (.cons s₁ (.cons (C₁.qenc t) .nil)) = oa
      intro hmap
      induction oa using OracleComp.inductionOn with
      | pure a => simpa [AllWFPaths, AllWFPathsB] using hmap
      | query_bind qy _ ih =>
          rcases qy with u | q0
          · simp only [AllWFPathsB, map_bind, construct_query_bind] at hmap ⊢
            exact fun v => ih v (hmap v)
          · simp only [AllWFPathsB, map_bind, construct_query_bind] at hmap ⊢
            exact fun y hy => ih y (hmap y hy))
  exact DslRedWFit.of_allWFPaths hdflt InvMid hMidI fun k hk t ht sMid hsMid =>
    allWFPathsB_handlerImpl_inr _ _ (hMidS k hk t ht sMid hsMid)

end AllWFPaths

/-! ## 3. Group A (`challSim` and `privRedB i`) -/

section GroupA

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}

/-- Unified `DslRedWFit` proof for both `challSim` (`i? = none`) and `privRedB i` (`i? = some i`). -/
private theorem fig8RedsInst_smSim_dslRedWFit
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ) (i? : Option ℕ) :
    DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (match i? with
       | none => (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).challSim
       | some i => (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).privRedB i) := by
  let P0 : CostedReduction (Computational.Proofs.SessionCostedFig8.Bundles.fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      (Fig8G Pt ℓ)
      (CryptoGames.SM.smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool :=
    challSimProg q (2 + 1) qep_c
  let P : CostedReduction (Computational.Proofs.SessionCostedFig8.Bundles.fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      (Fig8G Pt ℓ)
      (CryptoGames.SM.smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool :=
    { σ := P0.σ
      init := P0.init
      handle := CryptoGames.SM.simHandleC q (2 + 1) qep_c i?
      finish := match i? with
        | none => P0.finish
        | some i => (privRedBProg q (2 + 1) qep_c i).finish }
  have hP : DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam P) := by
    unfold compileSmAtomic
    refine dslRedWFit_guardRed_pos hℓ (dslRedWFit_compilePureAuxRed
      (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
      P (toDenSM ℓ Pt) (idOf .A, idOf .B)
      (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
      (smOpMacro_eval ℓ Pt C Dh encPt encT idOf lam)
      (fun s z => .of_eq (smPureAuxBundle_samp_eval ℓ Pt C Dh encPt encT idOf lam s z))
      (fun g z => .of_eq (smPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam g z))
      (fig8AdaptQ_eval_sm ℓ Pt C Dh encPt encT lam)
      (fig8AdaptR_eval_sm ℓ Pt C Dh encPt encT lam)
      (sharedWF_f8_default ℓ w n q) (fun k v => MirrorBoundInv q k v) ?_ ?_)
    · dsimp only [P, P0, challSimProg]; rw [simInitC_eval]
      exact (AllWFPathsB.liftM_probComp (k := none) (sharedWF_f8 Pt ℓ w n q) ($ᵗ Bool)
        fun _ _ => trivial).bind (k₂ := none) fun b _ => AllWFPathsB.pure (by simp [MirrorBoundInv])
    · intro k hk t _ v hInv
      set st := mirrorDec v
      have hv : v = mirrorEnc st := (mirrorEnc_mirrorDec v).symm
      have hTrans : st.trans.length ≤ q := by
        have : st.trans.length + (k + 1) ≤ q := hInv.1; omega
      have hChall : st.chall.length ≤ q := by
        have : st.chall.length + (k + 1) ≤ q := hInv.2; omega
      have hInv0 : MirrorBoundInv (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
          (Coins := BitVec 256) (RCoins := Unit) q k (mirrorEnc st) := by
        rw [← hv]; exact hInv.mono (Nat.le_succ k)
      rw [hv]
      rcases t with (((⟨P', msg, r⟩ | ⟨P', m₀, m₁, r⟩) | ⟨P', c⟩) | ⟨P', c⟩) | P'
      · rw [show ((P.impl (.inr (.inl (.inl (.inl (.inl (P', msg, r))))))).run (mirrorEnc st)) = _ from
          handlerImpl_simHandleC_tr q (2 + 1) qep_c i? st P' msg r]
        simp only [CryptoGames.SM.Thm1.simTransmit, StateT.run_bind, StateT.run_get,
          StateT.run_lift, bind_assoc, pure_bind, map_bind]
        refine (AllWFPathsB.query_inr (sharedWF_f8 Pt ℓ w n q) _).to_allWFPaths.bind (k₂ := none)
          fun res hres => ?_
        rcases res with _ | ct
        · simp only [StateT.run_pure, map_pure, Prod.map]; exact AllWFPathsB.pure ⟨hres, hInv0⟩
        · rcases hep : st.epMgmt (2 + 1) qep_c P' r.isSome with _ | s₁
          · simp only [StateT.run_pure, map_pure, Prod.map]; exact AllWFPathsB.pure ⟨hres, hInv0⟩
          · exact AllWFPathsB.pure ⟨hres, mirrorBoundInv_record _ hInv hep⟩
      · cases i? with
        | none | some i =>
            first
            | (rw [show ((P.impl (.inr (.inl (.inl (.inl (.inr (P', m₀, m₁, r))))))).run (mirrorEnc st)) = _ from
                handlerImpl_simHandleC_ch_none q (2 + 1) qep_c st P' m₀ m₁ r]
               simp only [CryptoGames.SM.Thm1.simChall, CryptoGames.SM.Thm1.simSend,
                 StateT.run_bind, StateT.run_get, pure_bind])
            | (rw [show ((P.impl (.inr (.inl (.inl (.inl (.inr (P', m₀, m₁, r))))))).run (mirrorEnc st)) = _ from
                handlerImpl_simHandleC_ch_some q (2 + 1) qep_c i st P' m₀ m₁ r]
               simp only [CryptoGames.SM.ThmB.simChall, CryptoGames.SM.ThmB.simSend,
                 StateT.run_bind, StateT.run_get, pure_bind])
            rcases hep : st.epMgmt (2 + 1) qep_c P' r.isSome with _ | s₁
            · simp only [StateT.run_pure, map_pure, Prod.map]
              exact AllWFPathsB.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
            · dsimp only
              by_cases hsc : !(s₁.safeCh (2 + 1) P')
              · simp only [hsc, ↓reduceIte, StateT.run_pure, map_pure, Prod.map]
                exact AllWFPathsB.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
              · simp only [hsc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                  bind_assoc, pure_bind, map_bind]
                try (by_cases hti : s₁.epoch P' = i <;>
                  [simp only [hti, ↓reduceIte]; (by_cases hlt : s₁.epoch P' < i <;> simp only [hti, hlt, ↓reduceIte])])
                all_goals
                  refine (AllWFPathsB.query_inr (sharedWF_f8 Pt ℓ w n q) _).to_allWFPaths.bind (k₂ := none)
                    fun res hres => ?_
                  rcases res with _ | ct
                  · simp only [StateT.run_pure, map_pure, Prod.map]
                    exact AllWFPathsB.pure ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩
                  · first
                    | exact AllWFPathsB.pure ⟨sharedWF_f8_ch_of_ch hres, mirrorBoundInv_record _ hInv hep⟩
                    | exact AllWFPathsB.pure ⟨sharedWF_f8_ch_of_tr hres, mirrorBoundInv_record _ hInv hep⟩
      · rw [show ((P.impl (.inr (.inl (.inl (.inr (P', c)))))).run (mirrorEnc st)) = _ from
          handlerImpl_simHandleC_dl_trunc q (2 + 1) qep_c i? rfl st P' c hTrans hChall]
        refine (AllWFPathsB.query_inr (sharedWF_f8 Pt ℓ w n q) _).to_allWFPaths.bind (k₂ := none)
          fun res hres => ?_
        rcases res with _ | (_ | ⟨t', i', m'⟩)
        · exact AllWFPathsB.pure ⟨hres, hInv0⟩
        · exact AllWFPathsB.pure ⟨hres, hInv0⟩
        · rcases htr : st.inTransit P'.other c with _ | rec_
          · exact AllWFPathsB.pure ⟨hres, hInv0⟩
          · refine AllWFPathsB.pure ⟨?_, mirrorBoundInv_accept_take P' rec_.pos hInv⟩
            split_ifs
            · exact sharedWF_f8_dl_erase_msg hPtFixed hWin hℓ hW hres
            · exact hres
      · rw [show ((P.impl (.inr (.inl (.inr (P', c))))).run (mirrorEnc st)) = _ from
          handlerImpl_simHandleC_ij_trunc q (2 + 1) qep_c i? st P' c hTrans hChall]
        refine (AllWFPathsB.query_inr (sharedWF_f8 Pt ℓ w n q) _).to_allWFPaths.bind (k₂ := none)
          fun res hres => ?_
        rcases res with _ | (_ | ⟨t', i', m'⟩)
        · exact AllWFPathsB.pure ⟨hres, hInv0⟩
        · exact AllWFPathsB.pure ⟨hres, hInv0⟩
        · exact AllWFPathsB.pure ⟨hres, mirrorBoundInv_accept_take P' ⟨P'.other, t', i'⟩ hInv⟩
      · rw [show ((P.impl (.inr (.inr P'))).run (mirrorEnc st)) = _ from
          handlerImpl_simHandleC_cr q (2 + 1) qep_c i? st P' hTrans]
        simp only [CryptoGames.SM.Thm1.simCorr, StateT.run_bind, StateT.run_get, StateT.run_lift,
          bind_assoc, pure_bind, map_bind]
        refine (AllWFPathsB.query_inr (sharedWF_f8 Pt ℓ w n q) (.inr P')).to_allWFPaths.bind (k₂ := none)
          fun res hres => ?_
        rcases res with _ | stP
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
            map_pure, Prod.map]
          exact AllWFPathsB.pure ⟨hres, hInv0⟩
        · simp only [Option.isSome_some, ↓reduceIte]
          exact AllWFPathsB.pure ⟨hres, mirrorBoundInv_afterCorr P' hInv⟩
  cases i? <;> exact hP

theorem fig8RedsInst_challSim_dslRedWFit
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ) :
    DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).challSim) :=
  fig8RedsInst_smSim_dslRedWFit hPtFixed hWin hℓ hW Dh encPt C codec encT idOf lam qep_c none

theorem fig8RedsInst_privRedB_dslRedWFit
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c i : ℕ) :
    DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).privRedB i) :=
  fig8RedsInst_smSim_dslRedWFit hPtFixed hWin hℓ hW Dh encPt C codec encT idOf lam qep_c (some i)

end GroupA

end Computational.Proofs.WordRAM.Session.Fig8WFitBase
