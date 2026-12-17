/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit and OuterDFDslFitHoles appear in exported theorems
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorems
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import compileSmDFAtomic, compileCkaDFAtomic, compilePrngDFAtomic, and compileFsDFAtomic appear in exported combinators
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# `sharedWF_df` Codec Characterizations, `DslRedWFit` Compiler Combinators, and `challSimDF` (`OuterDFReachWFCodec`)

**Not trusted.** Provides the shared semantic answer-fit foundation for `OuterDFDslFitHoles`:
* `BitCodec` bit-length bounds & `w`-free `sharedWF_df` per-tag constructors;
* Generic `DslRedWFit` compiler combinators (`compilePureAuxRed`, `compile{Cka,Prng,Fs}DFAtomic`,
  `clampDFRed`, `clampDFFsRed`);
* Unconditional `DslRedWFit` for `challSimDF` on `v1SessionRedsHaltedClamped` and `dfQueryFit`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits OracleRangeCodec RAMWidthOK RAMWordWindow natToBits)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  FSAEADTag SMTagDF atomicSig atomicFig8Ops
  ckaTargetIface prngTargetIface fsaeadHeaderIface fig8SmIfaceDF fig8SmCodecDF
  handlerImpl boolToParty partyToBool
  lpubT lpubV lpubOfV wireSaltCtT wireSaltCtV wireSaltCtOfV lctT lctV lctOfV
  fsSendStT fsSendStV fsRecvStT fsRecvStV ckaStT ckaStV
  fig8CtT fig8CtV fig8CtOfV fig8StT fig8StV smRrT smRrEnc)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASamp ckaIface ckaSMCodecDF)
open CryptoGames.PRFPRNG (prngIface prngSMCodecDF fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult)
open CryptoGames.SM (RecvResult SMSamp smIfaceDF smCodecDF challSimDF'PaperProg)
open CryptoGames.SM.Construction (Header PartyState)
open CryptoGames.SM.Construction.DeliverForge (simImplDF'Paper simTransmitDF'Paper simChallDF'Paper
  simDeliverDF simInjectDF simCorrDFPaper simDeliverForgeDF)
open CryptoGames.Ratchet.LibsignalInst (Salt32 LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsPaper v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq)
open CryptoVerification.E2E.RAM (Fig8DFG FsG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsHdrOfQ fsHdrAnsBack
  fig8DFToQ fig8DFOfQ fig8DFAnsBack fsaeadHeaderWireBij fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap fig8DFAnsCap
  sharedWF_fs sharedWF_df sharedWF_df_dflt sessQueryMaxF8 sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom sessionClassesAbs fig8DFQueryFit_imp_allGameQueriesFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal mapEnvAux guardRed guardRed_pos)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle PureAuxAdapters
  compilePureAuxComp compilePureAuxComp_eval callAdaptR_eval compilePureAuxRed)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed clampDFRed clampDFFsRed
  clampSessionCostedReductions clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductionFamily_of_gt)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM fSortCKA toDenCKA
  smDFToFig8Adapters ckaDFToFig8Adapters fig8SplitIn_eval
  fig8AdaptQDF_eval_sm fig8AdaptRDF_eval_sm fig8AdaptQDF_eval_cka fig8AdaptRDF_eval_cka)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow fig8CkaOpsShallow
  sampBV256Atomic smOpMacro_eval ckaOpMacro_eval
  smDFPureAuxBundle smDFPureAuxBundle_samp_eval smDFPureAuxBundle_query_eval
  ckaPureAuxBundle ckaPureAuxBundle_samp_eval_atomic ckaPureAuxBundle_query_eval
  prngPureAuxBundle prngPureAuxBundle_samp_eval_atomic prngPureAuxBundle_query_eval
  fsPureAuxBundle fsPureAuxBundle_samp_eval_atomic fsPureAuxBundle_query_eval
  compileSmDFAtomic compileCkaDFAtomic compilePrngDFAtomic compileFsDFAtomic)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (coinBranchRed)

/-! ## 1. `OracleComp` support & `BitCodec` length helpers -/

section CodecHelpers

/-- Simulating `oa : OracleComp spec α` against any stateful `QueryImpl` can only produce outputs
already in `support oa`. -/
theorem mem_support_of_mem_support_simulateQ_run {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) :
    ∀ (s : σ) {p : α × σ}, p ∈ support ((simulateQ impl oa).run s) → p.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; supp_solve
  | query_bind q _ ih =>
    intro _ _ hp; supp_norm [simulateQ_spec_query]
    exact ⟨_, mem_support_query q _, ih _ _ ‹_›⟩

/-- Any `ProbComp` lifted via `(unifSpec + W).query ∘ .inl` preserves `Inv` under `ImplWFit`. -/
theorem support_simulateQ_liftP_inv {ιW σ α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv)
    (fwdU : (u : ℕ) → OracleComp (unifSpec + W) (unifSpec.Range u))
    (hfwd : ∀ u, fwdU u = liftM ((unifSpec + W).query (.inl u))) (oa : ProbComp α) :
    ∀ (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (simulateQ fwdU oa)).run s),
        q.1 ∈ support oa ∧ Inv q.2 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; supp_solve
  | query_bind u _ ih =>
    intro s hs q hq; supp_norm [simulateQ_spec_query, hfwd u]
    obtain ⟨hq1, hq2⟩ := ih _ _ (hFit.coin_inv u s hs _ ‹_›) q ‹_›
    exact ⟨⟨_, mem_support_query u _, hq1⟩, hq2⟩

private theorem natToBits_length_le : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, m, hm => by have : m = 0 := (by omega); subst this; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hm => by
      simp only [natToBits, List.length_cons]
      have := natToBits_length_le k ((m + 1) / 2) (by rw [Nat.pow_succ] at hm; omega); omega

private theorem flatMap_pair_bool_length :
    ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | b :: tl => by
      change (true :: b :: (tl.flatMap fun x => [true, x])).length = 2 * (b :: tl).length
      have := flatMap_pair_bool_length tl; list_solve

private theorem encode_nat_length_eq (m : ℕ) :
    (BitCodec.encode m).length = 2 * (natToBits m).length + 2 := by
  change (((natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_bool_length]; rfl

theorem encode_nat_length_le {k m : ℕ} (hm : m < 2 ^ k) :
    (BitCodec.encode m).length ≤ 2 * k + 2 := by
  rw [encode_nat_length_eq]; have := natToBits_length_le k m hm; omega

private theorem encode_elem_le_encode_list {α : Type} [BitCodec α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (BitCodec.encode x).length < (BitCodec.encode xs).length := by
  induction xs with
  | nil => nomatch hx
  | cons y tl ih =>
    change (BitCodec.encode x).length < (true :: (BitCodec.encode y ++ BitCodec.encode tl)).length
    rcases List.mem_cons.mp hx with rfl | htl
    · list_solve
    · have := ih htl; list_solve

private theorem encode_list_length_ge {α : Type} [BitCodec α] (xs : List α) :
    xs.length < (BitCodec.encode xs).length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x tl ih =>
    change (x :: tl).length < (true :: (BitCodec.encode x ++ BitCodec.encode tl)).length
    list_solve

end CodecHelpers

/-! ## 2. `w`-free `sharedWF_df` reduction & per-tag constructors -/

section SharedWFConstructors

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]

section SharedWFParams

variable {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)

include hWin hℓ hq32 hW

private theorem fig8DFAnsCap_lt_two_pow (g : SMTagDF) : fig8DFAnsCap ℓ q n g < 2 ^ w := by
  cases g with
  | cr =>
    dsimp only [fig8DFAnsCap]
    exact lt_of_lt_of_le (by omega : 2 ^ 28 * (q + 2) < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hWin.1)
  | tr | ch | dl | ij | df =>
    dsimp only [fig8DFAnsCap]
    have hSlot := sessQueryMaxSlot_fits_headroom hWin hℓ hW
    have h2 : sessQueryMaxSlot ℓ n + 36 * ℓ + 2 ^ 25 ≤
        1024 * w * (sessQueryMaxSlot ℓ n + 36 * ℓ + 2 ^ 25) :=
      Nat.le_mul_of_pos_left _ (by have := hWin.1; omega)
    unfold sessQueryMaxSlot at hSlot h2; omega

variable (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

include hPt

private theorem sharedWF_df_of_len_and_lt60
    (t : (Fig8DFG Pt ℓ).Domain) (y : (Fig8DFG Pt ℓ).Range t)
    (hLen : ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) t).encode y).length ≤
      fig8DFAnsCap ℓ q n (fig8DFOfQ ℓ Pt t).1)
    (hVR : ∀ P (s : Fig8St Pt), HEq y (some s) → t = .inl (.inr P) → ∀ k > s.tcur, s.vR k = none)
    (hLt60 : ∀ g x (h : t = fig8DFToQ ℓ Pt g x),
      NatLeavesLt (2 ^ 60) ((fig8SmIfaceDF ℓ Pt).cod g) (fig8DFAnsBack ℓ Pt g x (h ▸ y))) :
    sharedWF_df Pt ℓ w n q t y := by
  refine ⟨?_, hLen, ?_, hLt60⟩
  · obtain ⟨kPt, hkPt, hPtEq⟩ := hPt
    have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
    have h2_60 : 2 ^ 60 ≤ 2 ^ w := le_trans (by decide : 2 ^ 60 ≤ 2 ^ 64) hPow64
    have hPlain : ∀ m : Plain ℓ, Fits w (aEnc ℓ Pt .plain m).length := fun m => by
      change (BitCodec.encode m).length < 2 ^ w; rw [vector_bv8_length]; omega
    have hPtFits : ∀ p : Pt, Fits w (aEnc ℓ Pt .pt p).length := fun p => by
      change (BitCodec.encode p).length < 2 ^ w; rw [hPtEq p]; omega
    have hOptPt : ∀ op : Option Pt, ValFitsW w (aEnc ℓ Pt) (.opt (.base .pt)) op := by
      rintro (_ | p); exact trivial; exact hPtFits p
    have hBV : ∀ {k} (hk : k ≤ 256) (x : BitVec k), (BitCodec.encode x).length < 2 ^ w := fun hk x => by
      rw [encode_bitVec_length]; omega
    intro g x h; subst h
    have hNat := hLt60 g x rfl
    have hCapLt : ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) (fig8DFToQ ℓ Pt g x)).encode y).length < 2 ^ w :=
      lt_of_le_of_lt hLen (fig8DFAnsCap_lt_two_pow hWin hℓ hq32 hW _)
    cases g with
    | tr | ch =>
      rcases y with _ | ⟨⟨ep, optT⟩, idx, ⟨ser, mac⟩, salt⟩
      · exact trivial
      · dsimp only [fig8DFAnsBack, Option.map, fig8CtV, lctV, wireSaltCtV, NatLeavesLt] at hNat ⊢
        have hSerLe : (BitCodec.encode ser).length ≤
            ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) (fig8DFToQ ℓ Pt _ x)).encode
              (some ((ep, optT), idx, (ser, mac), salt))).length := by
          change (BitCodec.encode ser).length ≤ (true :: (BitCodec.encode (ep, optT) ++
              (BitCodec.encode idx ++ (BitCodec.encode (ser, mac) ++ BitCodec.encode salt)))).length
          bound_solve
        exact ⟨⟨lt_of_lt_of_le hNat.1.1 h2_60, hOptPt optT⟩, lt_of_lt_of_le hNat.2.1 h2_60,
          ⟨lt_of_le_of_lt hSerLe hCapLt, hBV (by omega) mac⟩, hBV le_rfl _⟩
    | dl | ij | df =>
      rcases y with _ | (_ | ⟨ep, idx, _ | ⟨⟨pn, pqmsg, salt, addrs⟩, m⟩⟩)
      · exact trivial
      · exact trivial
      · dsimp only [fig8DFAnsBack, Option.map, smRrEnc, NatLeavesLt] at hNat ⊢
        exact ⟨lt_of_lt_of_le hNat.1 h2_60, lt_of_lt_of_le hNat.2.1 h2_60, trivial⟩
      · dsimp only [fig8DFAnsBack, Option.map, smRrEnc, lpubV, NatLeavesLt] at hNat ⊢
        have hPubLe : (BitCodec.encode pqmsg).length + (BitCodec.encode addrs).length ≤
            ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) (fig8DFToQ ℓ Pt _ x)).encode
              (some (RecvResult.accepted ep idx (some (⟨pn, pqmsg, salt, addrs⟩, m))))).length := by
          change (BitCodec.encode pqmsg).length + (BitCodec.encode addrs).length ≤
            (true :: (true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++
              (true :: ((BitCodec.encode pn ++ (BitCodec.encode pqmsg ++
                (BitCodec.encode salt ++ BitCodec.encode addrs))) ++ BitCodec.encode m)))))).length
          list_solve
        refine ⟨lt_of_lt_of_le hNat.1 h2_60, lt_of_lt_of_le hNat.2.1 h2_60,
          ⟨hBV (by omega) pn, show (BitCodec.encode pqmsg).length < 2 ^ w by omega, hBV le_rfl _, ?_⟩, hPlain m⟩
        rcases addrs with _ | a
        · exact trivial
        · change (BitCodec.encode a).length < 2 ^ w
          change (BitCodec.encode pqmsg).length + (true :: BitCodec.encode a).length ≤ _ at hPubLe
          list_solve
    | cr =>
      rcases y with _ | s
      · exact trivial
      · dsimp only [fig8DFAnsBack, Option.map, fig8StV, NatLeavesLt] at hNat ⊢
        rcases hNat with ⟨_, _, hvS60, hvR60, _, _, htcur60⟩
        refine ⟨trivial, hBV le_rfl s.root, ?_, ?_, ?_, hOptPt s.curCkaMsg, lt_of_lt_of_le htcur60 h2_60⟩
        · cases hvS : s.vS with
          | none => exact trivial
          | some ss => rw [hvS] at hvS60; exact ⟨hBV le_rfl ss.chainKey, lt_of_lt_of_le hvS60.2 h2_60⟩
        · intro i _; dsimp only []
          by_cases hi : i ≤ s.tcur
          · cases hvRi : s.vR i with
            | none => exact trivial
            | some rs =>
              have h60i := hvR60 i; rw [hvRi] at h60i; dsimp only [fsRecvStV, ValFitsW]
              have hMem : some rs ∈ (List.range (s.tcur + 1)).map s.vR :=
                List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), hvRi⟩
              have hElemLt := encode_elem_le_encode_list hMem
              have hSkLt : rs.skippedKeys.length < (BitCodec.encode (some rs)).length := by
                change rs.skippedKeys.length < (true :: (BitCodec.encode rs.chainKey ++
                  (BitCodec.encode rs.lastIndex ++ BitCodec.encode rs.skippedKeys))).length
                have := encode_list_length_ge rs.skippedKeys; list_solve
              have hListLe : (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR)).length ≤
                  ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) (fig8DFToQ ℓ Pt .cr x)).encode (some s)).length := by
                change (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR)).length ≤
                  (true :: (BitCodec.encode s.id ++ (BitCodec.encode s.root ++
                    (BitCodec.encode s.vS ++ (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR) ++
                      (BitCodec.encode s.γ ++ (BitCodec.encode s.curCkaMsg ++ BitCodec.encode s.tcur))))))).length
                list_solve
              exact ⟨hBV le_rfl rs.chainKey, lt_of_lt_of_le h60i.2.1 h2_60,
                show rs.skippedKeys.length < 2 ^ w by omega,
                fun p hp => ⟨lt_of_lt_of_le (h60i.2.2 p hp).1 h2_60, hBV le_rfl p.2⟩⟩
          · rw [hVR (boolToParty x) s HEq.rfl rfl i (by omega)]; exact trivial
        · rcases s.γ with h | e; exact hPtFits h; exact hBV le_rfl e
  · rcases t with (((((_ | _) | _) | _) | P) | _) <;> cases y <;> try exact trivial
    exact hVR P _ HEq.rfl rfl

private theorem sharedWF_df_send_of_len
    (hdr : Header Pt) (hhdr : hdr.1 < 2 ^ 60) (e : ℕ × LibsignalCiphertextWithSalt32)
    (he60 : e.1 < 2 ^ 60) (heLen : (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25)
    (q_s : (Party × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256)) ⊕
      (Party × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
        Option (BitVec 256))) :
    match q_s with
    | .inl q_tr => sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl q_tr))))) (some (hdr, e))
    | .inr q_ch => sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr q_ch))))) (some (hdr, e)) := by
  obtain ⟨kPt, hkPt, hPtEq⟩ := hPt
  have hHdrLen : (BitCodec.encode hdr).length ≤ 700 := by
    rcases hdr with ⟨ep, _ | p⟩
    · change (BitCodec.encode ep ++ [false]).length ≤ 700
      have := encode_nat_length_le hhdr; list_solve
    · change (BitCodec.encode ep ++ (true :: BitCodec.encode p)).length ≤ 700
      have := encode_nat_length_le hhdr; have := hPtEq p; list_solve
  have hSendLen : (true :: (BitCodec.encode hdr ++ BitCodec.encode e)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    change (true :: BitCodec.encode e).length ≤ _ at heLen; list_solve
  have hSendNat : NatLeavesLt (2 ^ 60) ((fig8SmIfaceDF ℓ Pt).cod .tr)
      (Option.map (fun c : Fig8C Pt => fig8CtV (ℓ := ℓ) (Pt := Pt) c) (some (hdr, e))) := by
    rcases hdr with ⟨ep, _ | p⟩ <;> exact ⟨⟨hhdr, trivial⟩, he60, ⟨⟨trivial, trivial⟩, trivial⟩⟩
  rcases q_s with q_tr | q_ch
  · exact sharedWF_df_of_len_and_lt60 hWin hℓ hq32 hW ⟨kPt, hkPt, hPtEq⟩
      (.inl (.inl (.inl (.inl (.inl q_tr))))) (some (hdr, e)) hSendLen
      (by intro _ _ _ h; cases h) (fun g x hEq => by cases g <;> cases hEq; exact hSendNat)
  · exact sharedWF_df_of_len_and_lt60 hWin hℓ hq32 hW ⟨kPt, hkPt, hPtEq⟩
      (.inl (.inl (.inl (.inl (.inr q_ch))))) (some (hdr, e)) hSendLen
      (by intro _ _ _ h; cases h) (fun g x hEq => by cases g <;> cases hEq; exact hSendNat)

/-- Transfer an `FsG` `.ch` or `.tr` answer `y_fs` (`sharedWF_fs`) wrapped with `hdr`
(`hdr.1 < 2 ^ 60`) to a `Fig8DFG` `.ch` answer (`sharedWF_df`). -/
theorem sharedWF_df_ch_of_fs_len
    (q_ch : Party × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256))
    (hdr : Header Pt) (hhdr : hdr.1 < 2 ^ 60) (e : ℕ × LibsignalCiphertextWithSalt32) (he60 : e.1 < 2 ^ 60)
    (heLen : (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr q_ch))))) (some (hdr, e)) :=
  sharedWF_df_send_of_len hWin hℓ hq32 hW hPt hdr hhdr e he60 heLen (.inr q_ch)

/-- Constructor for `.tr` `some (hdr, e)` directly from `hdr.1 < 2 ^ 60`, `e.1 < 2 ^ 60`, and
`(BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25`. -/
theorem sharedWF_df_tr_of_len
    (q_tr : Party × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256))
    (hdr : Header Pt) (hhdr : hdr.1 < 2 ^ 60) (e : ℕ × LibsignalCiphertextWithSalt32) (he60 : e.1 < 2 ^ 60)
    (heLen : (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl q_tr))))) (some (hdr, e)) :=
  sharedWF_df_send_of_len hWin hℓ hq32 hW hPt hdr hhdr e he60 heLen (.inl q_tr)

private theorem sharedWF_df_rr_some
    (rr : RecvResult (LibsignalMsgPublicPart × Plain ℓ))
    (hrr : match rr with
      | .rejected => True
      | .accepted ep idx optM =>
          ep < 2 ^ 60 ∧ idx < 2 ^ 60 ∧ (BitCodec.encode optM).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (q_rr : (Party × Fig8C Pt) ⊕ (Party × Fig8C Pt) ⊕ (Party × Fig8C Pt × Fig8C Pt)) :
    match q_rr with
    | .inl q_dl => sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr q_dl)))) (some rr)
    | .inr (.inl q_ij) => sharedWF_df Pt ℓ w n q (.inl (.inl (.inr q_ij))) (some rr)
    | .inr (.inr q_df) => sharedWF_df Pt ℓ w n q (.inr q_df) (some rr) := by
  have hLenCore : ∀ {k : ℕ} (t : (Fig8DFG Pt ℓ).Domain)
      (hcap : fig8DFAnsCap ℓ q n (fig8DFOfQ ℓ Pt t).1 = k)
      (hk : 2 * n + 48 * ℓ + 2 ^ 25 + 250 ≤ k),
      (BitCodec.encode (some rr)).length ≤ fig8DFAnsCap ℓ q n (fig8DFOfQ ℓ Pt t).1 := by
    intro k t hcap hk; rw [hcap]
    rcases rr with _ | ⟨ep, idx, optM⟩
    · change 2 ≤ _; omega
    · obtain ⟨hep, hidx, hmLen⟩ := hrr
      have := encode_nat_length_le hep; have := encode_nat_length_le hidx
      change (true :: (true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ BitCodec.encode optM)))).length ≤ _
      list_solve
  have hNatCore : NatLeavesLt (2 ^ 60) ((fig8SmIfaceDF ℓ Pt).cod .dl)
      (Option.map (smRrEnc (fun pm : LibsignalMsgPublicPart × Plain ℓ => (lpubV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)))
        (some rr)) := by
    rcases rr with _ | ⟨ep, idx, optM⟩
    · exact trivial
    · obtain ⟨hep, hidx, _⟩ := hrr
      dsimp only [Option.map, smRrEnc, NatLeavesLt]; refine ⟨hep, hidx, ?_⟩
      rcases optM with _ | ⟨pub, m⟩
      · exact trivial
      · dsimp only [lpubV, NatLeavesLt]
        exact ⟨⟨trivial, trivial, trivial, by cases pub.addrs <;> exact trivial⟩, trivial⟩
  rcases q_rr with q_dl | q_ij | q_df
  · exact sharedWF_df_of_len_and_lt60 hWin hℓ hq32 hW hPt (.inl (.inl (.inl (.inr q_dl)))) (some rr)
      (hLenCore _ rfl (by dsimp only [fig8DFOfQ, fig8DFAnsCap]; omega))
      (by intro _ _ _ h; cases h) (fun g x hEq => by cases g <;> cases hEq; exact hNatCore)
  · exact sharedWF_df_of_len_and_lt60 hWin hℓ hq32 hW hPt (.inl (.inl (.inr q_ij))) (some rr)
      (hLenCore _ rfl (by dsimp only [fig8DFOfQ, fig8DFAnsCap]; omega))
      (by intro _ _ _ h; cases h) (fun g x hEq => by cases g <;> cases hEq; exact hNatCore)
  · exact sharedWF_df_of_len_and_lt60 hWin hℓ hq32 hW hPt (.inr q_df) (some rr)
      (hLenCore _ rfl (by dsimp only [fig8DFOfQ, fig8DFAnsCap]; omega))
      (by intro _ _ _ h; cases h) (fun g x hEq => by cases g <;> cases hEq; exact hNatCore)

/-- Constructor for `.dl` `some rr` from `ep < 2 ^ 60`, `idx < 2 ^ 60`, and
`(BitCodec.encode optM).length ≤ 2 * n + 48 * ℓ + 2 ^ 25`. -/
theorem sharedWF_df_dl_some (q_dl : Party × Fig8C Pt)
    (rr : RecvResult (LibsignalMsgPublicPart × Plain ℓ)) (hrr : match rr with
      | .rejected => True
      | .accepted ep idx optM =>
          ep < 2 ^ 60 ∧ idx < 2 ^ 60 ∧
          (BitCodec.encode optM).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr q_dl)))) (some rr) :=
  sharedWF_df_rr_some hWin hℓ hq32 hW hPt rr hrr (.inl q_dl)

/-- Constructor for `.ij` `some rr` from `ep < 2 ^ 60`, `idx < 2 ^ 60`, and
`(BitCodec.encode optM).length ≤ 2 * n + 48 * ℓ + 2 ^ 25`. -/
theorem sharedWF_df_ij_some (q_ij : Party × Fig8C Pt)
    (rr : RecvResult (LibsignalMsgPublicPart × Plain ℓ)) (hrr : match rr with
      | .rejected => True
      | .accepted ep idx optM =>
          ep < 2 ^ 60 ∧ idx < 2 ^ 60 ∧
          (BitCodec.encode optM).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inr q_ij))) (some rr) :=
  sharedWF_df_rr_some hWin hℓ hq32 hW hPt rr hrr (.inr (.inl q_ij))

/-- Constructor for `.df` `some rr` from `ep < 2 ^ 60`, `idx < 2 ^ 60`, and
`(BitCodec.encode optM).length ≤ 2 * n + 48 * ℓ + 2 ^ 25`. -/
theorem sharedWF_df_df_some (q_df : Party × Fig8C Pt × Fig8C Pt)
    (rr : RecvResult (LibsignalMsgPublicPart × Plain ℓ)) (hrr : match rr with
      | .rejected => True
      | .accepted ep idx optM =>
          ep < 2 ^ 60 ∧ idx < 2 ^ 60 ∧
          (BitCodec.encode optM).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inr q_df) (some rr) :=
  sharedWF_df_rr_some hWin hℓ hq32 hW hPt rr hrr (.inr (.inr q_df))

end SharedWFParams

private theorem encode_skipped_list_le : ∀ sk : List (ℕ × BitVec 256), (∀ p ∈ sk, p.1 < 2 ^ 60) →
      (BitCodec.encode sk).length ≤ 380 * sk.length + 1
  | [], _ => by decide
  | (idx, mk) :: tl, h => by
      change (true :: ((BitCodec.encode idx ++ BitCodec.encode mk) ++ BitCodec.encode tl)).length ≤ _
      have := encode_nat_length_le (h (idx, mk) (List.Mem.head _))
      have := encode_skipped_list_le tl (fun p hp => h p (List.Mem.tail _ hp))
      bound_solve

@[expose] def optRsSkipCount :
    Option (RatchetReceiverState (BitVec 256) (BitVec 256)) → ℕ
  | none => 0
  | some rs => rs.skippedKeys.length

private theorem encode_opt_rs_list_le :
    ∀ l : List (Option (RatchetReceiverState (BitVec 256) (BitVec 256))),
      (∀ o ∈ l, ∀ rs, o = some rs → rs.lastIndex < 2 ^ 60 ∧ ∀ p ∈ rs.skippedKeys, p.1 < 2 ^ 60) →
      (BitCodec.encode l).length ≤ 382 * l.length + 380 * (l.map optRsSkipCount).sum + 1
  | [], _ => by simp; decide
  | none :: tl, h => by
      change (true :: ([false] ++ BitCodec.encode tl)).length ≤ _
      have := encode_opt_rs_list_le tl (fun o ho => h o (List.Mem.tail _ ho))
      simp only [List.map_cons, List.sum_cons, optRsSkipCount]; list_solve
  | some rs :: tl, h => by
      change (true :: ((true :: (BitCodec.encode rs.chainKey ++
        (BitCodec.encode rs.lastIndex ++ BitCodec.encode rs.skippedKeys))) ++
        BitCodec.encode tl)).length ≤ _
      obtain ⟨hLast, hSk60⟩ := h (some rs) (List.Mem.head _) rs rfl
      have := encode_nat_length_le hLast
      have := encode_skipped_list_le rs.skippedKeys hSk60
      have := encode_opt_rs_list_le tl (fun o ho => h o (List.Mem.tail _ ho))
      simp only [List.map_cons, List.sum_cons, optRsSkipCount]; bound_solve

/-- Constructor for `.cr` `some s` from `s.tcur ≤ q + 16`, `vR` support `≤ s.tcur`,
all `Nat` fields `< 2 ^ 60`, and total skipped-key count across `0 .. s.tcur` bounded by
`60000 * (q + 2)`. -/
theorem sharedWF_df_cr_some {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (P : Party) (s : Fig8St Pt)
    (htcur : s.tcur ≤ q + 16) (hVR : ∀ k > s.tcur, s.vR k = none)
    (hvS : ∀ ss, s.vS = some ss → ss.lastIndex < 2 ^ 60) (hvR60 : ∀ ep rs, s.vR ep = some rs →
      rs.lastIndex < 2 ^ 60 ∧ ∀ p ∈ rs.skippedKeys, p.1 < 2 ^ 60)
    (hSkSum : (((List.range (s.tcur + 1)).map s.vR).map optRsSkipCount).sum ≤ 60000 * (q + 2)) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some s) := by
  obtain ⟨kPt, hkPt, hPtEq⟩ := hPt
  have htcur60 : s.tcur < 2 ^ 60 := by omega
  refine sharedWF_df_of_len_and_lt60 hWin hℓ hq32 hW ⟨kPt, hkPt, hPtEq⟩
    (.inl (.inr P)) (some s) ?_ (fun _ s' hs' _ => by cases heq_iff_eq.mp hs'; exact hVR) ?_
  · dsimp only [fig8DFOfQ, fig8DFAnsCap]
    have hvSLen : (BitCodec.encode s.vS).length ≤ 380 := by
      cases hvS0 : s.vS with
      | none => change 1 ≤ 380; omega
      | some ss =>
        change (true :: (BitCodec.encode ss.chainKey ++ BitCodec.encode ss.lastIndex)).length ≤ 380
        have := encode_nat_length_le (hvS ss hvS0); bound_solve
    have hγLen : (BitCodec.encode s.γ).length ≤ 513 := by
      rcases s.γ with h | e
      · change (false :: BitCodec.encode h).length ≤ 513; have := hPtEq h; list_solve
      · change (true :: BitCodec.encode e).length ≤ 513; bound_solve
    have hCurLen : (BitCodec.encode s.curCkaMsg).length ≤ 513 := by
      rcases s.curCkaMsg with _ | p
      · change 1 ≤ 513; omega
      · change (true :: BitCodec.encode p).length ≤ 513; have := hPtEq p; list_solve
    have htcurLen := encode_nat_length_le htcur60
    have hvRLen := encode_opt_rs_list_le ((List.range (s.tcur + 1)).map s.vR)
      (fun o ho rs hrs => by obtain ⟨ep, _, hep⟩ := List.mem_map.mp ho; exact hvR60 ep rs (hep.trans hrs))
    simp only [List.length_map, List.length_range] at hvRLen
    have hidLen : (BitCodec.encode s.id).length = 1 := by cases s.id <;> rfl
    change (true :: (BitCodec.encode s.id ++ (BitCodec.encode s.root ++
      (BitCodec.encode s.vS ++ (BitCodec.encode ((List.range (s.tcur + 1)).map s.vR) ++
        (BitCodec.encode s.γ ++ (BitCodec.encode s.curCkaMsg ++
          BitCodec.encode s.tcur))))))).length ≤ 2 ^ 28 * (q + 2)
    bound_solve
  · intro g x hEq; cases g <;> cases hEq
    dsimp only [fig8DFAnsBack, Option.map, fig8StV, NatLeavesLt]
    refine ⟨trivial, trivial, ?_, ?_, by cases s.γ <;> exact trivial,
      by cases s.curCkaMsg <;> exact trivial, htcur60⟩
    · cases hvS0 : s.vS with
      | none => exact trivial
      | some ss => exact ⟨trivial, hvS ss hvS0⟩
    · intro ep; cases hvR0 : s.vR ep with
      | none => exact trivial
      | some rs => obtain ⟨h1, h2⟩ := hvR60 ep rs hvR0; exact ⟨trivial, h1, fun p hp => ⟨h2 p hp, trivial⟩⟩

private theorem sharedWF_df_dl_clear_msg {ℓ w n q : ℕ}
    (P : Party) (c : Fig8C Pt) {ep idx : ℕ} {m : Option (LibsignalMsgPublicPart × Plain ℓ)}
    (h : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr (P, c))))) (some (RecvResult.accepted ep idx m))) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr (P, c)))))
      (some (RecvResult.accepted ep idx none)) := by
  rcases h with ⟨hVal, hLen, _, hNat⟩
  refine ⟨fun g x hEq => by
      cases g <;> cases hEq
      have hV0 := hVal .dl x rfl; dsimp only [fig8DFAnsBack, Option.map, smRrEnc, ValFitsW] at hV0 ⊢
      exact ⟨hV0.1, hV0.2.1, trivial⟩,
    ?_, trivial, fun g x hEq => by
      cases g <;> cases hEq
      have hN0 := hNat .dl x rfl; dsimp only [fig8DFAnsBack, Option.map, smRrEnc, NatLeavesLt] at hN0 ⊢
      exact ⟨hN0.1, hN0.2.1, trivial⟩⟩
  dsimp only [fig8DFOfQ] at hLen ⊢
  rcases m with _ | pm
  · exact hLen
  · change (true :: (true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false])))).length ≤ _
    change (true :: (true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++
      (true :: BitCodec.encode pm))))).length ≤ _ at hLen
    list_solve

end SharedWFConstructors

/-! ## 3. Generic `DslRedWFit` compiler combinators -/

section CompilerCombinators

set_option quotPrecheck false in
local notation "CkaI(" ℓ ", " Pt ")" =>
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    sampBV256Atomic sampBV256Atomic sampBV256Atomic ($ᵗ Pt) sampBV256Atomic

set_option quotPrecheck false in
local notation "PrngI(" ℓ ", " Pt ")" =>
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    sampBV256Atomic sampBV256Atomic sampBV256Atomic ($ᵗ Pt) sampBV256Atomic

set_option quotPrecheck false in
local notation "FsI(" ℓ ", " Pt ")" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    sampBV256Atomic sampBV256Atomic sampBV256Atomic ($ᵗ Pt) sampBV256Atomic

set_option quotPrecheck false in
local notation "CkaCd(" ℓ ", " Pt ")" =>
  ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

set_option quotPrecheck false in
local notation "PrngCd(" ℓ ", " Pt ")" =>
  prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Any reduction whose `R.init` and `R.impl (.inr t)` preserve `Inv` and always emit `default`
satisfies `DslRedWFit`. -/
theorem dslRedWFit_const_default {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop} (Q_in : G.Domain → Prop) (qF : ℕ)
    (R : CostedReduction O I G Cd .unit .unit .bool .bool) (hdflt : ∀ t : G.Domain, WF_G t default)
    (hInit : ∃ sR₀ : R.σ.denote, R.init.eval (.cons () .nil) = pure ((), sR₀))
    (hStep : ∀ t sR, (R.impl (.inr t)).run sR = pure (default, sR)) :
    DslRedWFit WF_W WF_G Q_in qF R := by
  refine DslRedWFit.of_stateInv hdflt (fun _ _ => True) ?_ ?_
  · intro _ _ _ _ s₀ hs₀ p hp; obtain ⟨sR₀, hI⟩ := hInit; rw [hI] at hp; supp_solve
  · intro _ _ _ _ _ _ t _ sR s _ hs q hq; rw [hStep t sR] at hq; supp_solve

/-- `dummyFig8SmDFRed` satisfies `DslRedWFit` unconditionally whenever `hdflt` holds. -/
theorem dslRedWFit_dummyFig8SmDFRed {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    (hdflt : ∀ t, WF_G t default) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) (qF : ℕ) :
    DslRedWFit WF_W WF_G Q_in qF (dummyFig8SmDFRed ℓ C Dh encPt encT lam I) := by
  refine dslRedWFit_const_default Q_in qF _ hdflt ⟨(), rfl⟩ fun t sR => ?_
  rcases sR with ⟨⟩
  rcases t with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;> rfl

private theorem dslRedWFit_guardRed_df {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    (hdflt : ∀ t, WF_G t default) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qF : ℕ}
    (cond : Prop) [Decidable cond]
    (R : CostedReduction O I (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hR : cond → DslRedWFit WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF (guardRed cond R .unit (.inl .none) (.bool false)) := by
  by_cases hc : cond
  · rw [guardRed_pos hc]; exact hR hc
  · unfold guardRed; simp only [hc, ↓reduceIte]
    refine dslRedWFit_const_default Q_in qF _ hdflt ⟨(), rfl⟩ fun t sR => ?_
    rcases sR with ⟨⟩
    rcases t with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;> rfl

/-- Exact `DslRedWFit` transfer across `compilePureAuxRed` whenever `M` evaluates to `O₁`/`I₁`. -/
theorem dslRedWFit_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I₁ : Iface S₁ (unifSpec + W)} {I₂ : Iface S₂ (unifSpec + W)}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (Ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (hSplit : Ad.splitIn.eval (.cons () .nil) = (toVal M.fSort toDen .unit (), aux)) (hOpE : ∀ o z,
      (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) z) (.cons aux .nil)) =
        toVal M.fSort toDen (O₁.cod o) (O₁.eval o z))
    (hSampE : ∀ s z, (M.sampMacro s).eval (.cons (toVal M.fSort toDen (I₁.smp.sDom s) z) (.cons aux .nil)) =
        toVal M.fSort toDen (I₁.smp.sTy s) <$> I₁.liftP (I₁.smp.samp s z))
    (hQueryE : ∀ g z, (M.queryMacro g).eval (.cons (toVal M.fSort toDen (I₁.dom g) z) (.cons aux .nil)) =
        toVal M.fSort toDen (I₁.cod g) <$>
          (I₁.dec g z <$> (liftM ((unifSpec + W).query (I₁.enc g z)) : OracleComp (unifSpec + W) _)))
    (hQ : ∀ t : G.Domain, Ad.adaptQ.eval (.cons (C₂.qenc t) .nil) = toVal M.fSort toDen C₁.Q (C₁.qenc t))
    (hR : ∀ (t : G.Domain) (r₁ : C₁.R.denote),
      C₂.rdec t (Ad.adaptR.eval (.cons (toVal M.fSort toDen C₁.R r₁) (.cons (C₂.qenc t) .nil))) =
        C₁.rdec t r₁)
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} (hFitR : DslRedWFit WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF (compilePureAuxRed M Ad R) where
  default_fit := hFitR.default_fit
  step_fit hFit := by
    let mkSt : R.σ.denote → (compilePureAuxRed M Ad R).σ.denote :=
      fun s₁ => (toVal M.fSort toDen R.σ s₁, aux)
    obtain ⟨InvR₁, hCoin₁, hInit₁, hStep₁⟩ := hFitR.step_fit hFit
    have hInitEq : (compilePureAuxRed M Ad R).init.eval (.cons () .nil) =
        (fun p : Unit × R.σ.denote => ((), mkSt p.2)) <$> R.init.eval (.cons () .nil) := by
      simp only [compilePureAuxRed, Comp.eval, pure_bind, Expr.eval, Env.get, hSplit]
      rw [Comp.wkTop2_eval]
      change (do
        let x ← (compilePureAuxComp M R.init).eval (mapEnvAux M.fSort toDen aux (.cons () .nil))
        _) = _
      rw [compilePureAuxComp_eval M toDen aux hOpE hSampE hQueryE R.init (.cons () .nil), bind_map_left]
      simp only [map_eq_bind_pure_comp, Function.comp_def]
      exact bind_congr fun _ => rfl
    have hStepEq : ∀ (t : G.Domain) (s₁ : R.σ.denote),
        ((compilePureAuxRed M Ad R).impl (.inr t)).run (mkSt s₁) =
          Prod.map id mkSt <$> (R.impl (.inr t)).run s₁ := by
      intro t s₁
      simp only [CostedReduction.impl, handlerImpl, StateT.run_mk, compilePureAuxRed,
        Comp.eval, pure_bind, Expr.eval, Env.get, mkSt]
      have hq' : (Expr.wkTop1 Ad.adaptQ).eval (Env.cons (C₂.qenc t) (Env.cons aux
              (Env.cons (t := .prod (mapTy M.fSort R.σ) auxT)
                (toVal M.fSort toDen R.σ s₁, aux) (Env.cons (C₂.qenc t) Env.nil)))) =
          toVal M.fSort toDen C₁.Q (C₁.qenc t) := by
        rw [Expr.wkTop1_eval]; exact hQ t
      rw [hq', Comp.wkTop3_eval]
      have hm : Env.cons (toVal M.fSort toDen R.σ s₁)
          (Env.cons (toVal M.fSort toDen C₁.Q (C₁.qenc t)) (Env.cons aux Env.nil)) =
          mapEnvAux M.fSort toDen aux (.cons s₁ (.cons (C₁.qenc t) .nil)) := rfl
      dsimp only [compilePureAuxRed, Ty.denote]
      rw [hm, compilePureAuxComp_eval M toDen aux hOpE hSampE hQueryE R.handle
        (.cons s₁ (.cons (C₁.qenc t) .nil)), bind_map_left, bind_assoc, map_bind]
      refine OracleComp.bind_congr' rfl fun p => ?_
      simp only [pure_bind, map_pure, Prod.map, id_eq, toVal]
      congr 1; congr 1; rw [callAdaptR_eval]; exact hR t p.1
    refine ⟨fun k st₂ s => ∃ s₁, st₂ = mkSt s₁ ∧ InvR₁ k s₁ s,
      fun k u st₂ s q ⟨s₁, hst, hInv⟩ hs hq => ⟨s₁, hst, hCoin₁ k u s₁ s q hInv hs hq⟩,
      ?_, ?_⟩
    · intro s₀ hs₀ p hp
      simp only [hInitEq, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hp
      obtain ⟨q₀, hq₀, rfl⟩ := hp; obtain ⟨hI₁, hs'⟩ := hInit₁ s₀ hs₀ q₀ hq₀
      exact ⟨⟨q₀.1.2, rfl, hI₁⟩, hs'⟩
    · intro k hk t ht st₂ s ⟨s₁, hst, hInv⟩ hs q hq; subst hst
      simp only [hStepEq t s₁, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := hq; obtain ⟨hWF, hInv', hs'⟩ := hStep₁ k hk t ht s₁ s hInv hs q₀ hq₀
      exact ⟨hWF, ⟨q₀.1.2, rfl, hInv'⟩, hs'⟩

section AtomicCompilers

variable {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

private theorem dslRedWFit_compileSmDFAtomic
    {WF_W WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    (hdflt : ∀ t, WF_G t default) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qF : ℕ}
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      (Fig8DFG Pt ℓ)
      (smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool)
    (hR : ℓ < 10 ^ 6 → DslRedWFit WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  dslRedWFit_guardRed_df hdflt (ℓ < 10 ^ 6) _ fun hℓ =>
    dslRedWFit_compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenSM ℓ Pt) (idOf .A, idOf .B)
      (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
      (smOpMacro_eval ℓ Pt C Dh encPt encT idOf lam)
      (smDFPureAuxBundle_samp_eval ℓ Pt C Dh encPt encT idOf lam)
      (smDFPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam)
      (fig8AdaptQDF_eval_sm ℓ Pt C Dh encPt encT lam)
      (fig8AdaptRDF_eval_sm ℓ Pt C Dh encPt encT lam) (hR hℓ)

variable (B0 : ℕ)

/-- `compileCkaDFAtomic` preserves `DslRedWFit`. -/
theorem dslRedWFit_compileCkaDFAtomic
    {WF_W : ∀ t : (CryptoVerification.E2E.RAM.CkaG Pt).Domain, (CryptoVerification.E2E.RAM.CkaG Pt).Range t → Prop}
    {WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop} (hdflt : ∀ t, WF_G t default)
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qF : ℕ}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      CkaI(ℓ, Pt) (Fig8DFG Pt ℓ) CkaCd(ℓ, Pt) .unit .unit .bool .bool)
    (hR : ℓ < 10 ^ 6 → DslRedWFit WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_df hdflt (ℓ < 10 ^ 6) _ fun hℓ =>
    dslRedWFit_compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic)
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
      (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
      (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
      (ckaPureAuxBundle_samp_eval_atomic ℓ Pt C Dh encPt encT idOf lam B0)
      (ckaPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic)
      (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam)
      (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam) (hR hℓ)

/-- `compilePrngDFAtomic` preserves `DslRedWFit`. -/
theorem dslRedWFit_compilePrngDFAtomic
    {WF_W : ∀ t : (CryptoVerification.E2E.RAM.PrngG Pt).Domain,
      (CryptoVerification.E2E.RAM.PrngG Pt).Range t → Prop}
    {WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop} (hdflt : ∀ t, WF_G t default)
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qF : ℕ}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      PrngI(ℓ, Pt) (Fig8DFG Pt ℓ) PrngCd(ℓ, Pt) .unit .unit .bool .bool)
    (hR : ℓ < 10 ^ 6 → DslRedWFit WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_df hdflt (ℓ < 10 ^ 6) _ fun hℓ =>
    dslRedWFit_compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic)
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
      (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
      (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
      (prngPureAuxBundle_samp_eval_atomic ℓ Pt C Dh encPt encT idOf lam B0)
      (prngPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic)
      (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam)
      (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam) (hR hℓ)

/-- `compileFsDFAtomic` preserves `DslRedWFit`. -/
theorem dslRedWFit_compileFsDFAtomic
    {WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop}
    {WF_G : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop} (hdflt : ∀ t, WF_G t default)
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} {qF : ℕ}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      FsI(ℓ, Pt) (Fig8DFG Pt ℓ) PrngCd(ℓ, Pt) .unit .unit .bool .bool)
    (hR : ℓ < 10 ^ 6 → DslRedWFit WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_df hdflt (ℓ < 10 ^ 6) _ fun hℓ =>
    dslRedWFit_compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic)
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
      (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
      (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
      (fsPureAuxBundle_samp_eval_atomic ℓ Pt C Dh encPt encT idOf lam B0)
      (fsPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 sampBV256Atomic)
      (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam)
      (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam) (hR hℓ)

end AtomicCompilers

/-- `clampDFRed` preserves `DslRedWFit` when both `base` (for `t < qep_c + 2`) and `dummy` satisfy it. -/
theorem dslRedWFit_clampDFRed {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {qF : ℕ} (qep_c : ℕ)
    (base : Option ℕ → ℕ → CostedReduction O I G Cd .unit .unit .bool .bool)
    (dummy : CostedReduction O I G Cd .unit .unit .bool .bool) (tL : Option ℕ) (t : ℕ)
    (hbase : t < qep_c + 2 → DslRedWFit WF_W WF_G Q_in qF (base tL t))
    (hdummy : DslRedWFit WF_W WF_G Q_in qF dummy) :
    DslRedWFit WF_W WF_G Q_in qF (clampDFRed qep_c base dummy tL t) := by
  unfold clampDFRed; split_ifs with ht; exact hbase ht; exact hdummy

/-- `clampDFFsRed` preserves `DslRedWFit` when both `base` (for `t < qep_c + 2`) and `dummy` satisfy it. -/
theorem dslRedWFit_clampDFFsRed {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {qF : ℕ} (qep_c : ℕ)
    (base : Bool → Bool → ℕ → Option ℕ → ℕ → CostedReduction O I G Cd .unit .unit .bool .bool)
    (dummy : CostedReduction O I G Cd .unit .unit .bool .bool)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (hbase : t < qep_c + 2 → DslRedWFit WF_W WF_G Q_in qF (base stage la j tL t))
    (hdummy : DslRedWFit WF_W WF_G Q_in qF dummy) :
    DslRedWFit WF_W WF_G Q_in qF (clampDFFsRed qep_c base dummy stage la j tL t) := by
  unfold clampDFFsRed; split_ifs with ht; exact hbase ht; exact hdummy

end CompilerCombinators

/-! ## 4. Unconditional `DslRedWFit` for `challSimDF` on `v1SessionRedsHaltedClamped` -/

section ChallSimDF

private theorem sharedWF_df_tr_retag {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {P : Party} {m₁ : LibsignalMsgPublicPart × Plain ℓ} {ct : Fig8C Pt}
    (h : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl (P, m₁, none)))))) (some ct))
    (q_s : (Party × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256)) ⊕
      (Party × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
        Option (BitVec 256))) :
    match q_s with
    | .inl q_tr => sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl q_tr))))) (some ct)
    | .inr q_ch => sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr q_ch))))) (some ct) := by
  rcases h with ⟨hV, hL, _, hN⟩
  have hP : P = boolToParty (partyToBool P) := by cases P <;> rfl
  have hM : m₁ = (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV (ℓ := ℓ) (Pt := Pt) m₁.1), m₁.2) := by
    cases m₁; simp
  rw [hP, hM] at hV hN
  rcases q_s with q_tr | q_ch <;>
    exact ⟨fun g x hEq => by cases g <;> cases hEq; exact hV .tr (partyToBool P, ((lpubV (ℓ := ℓ) (Pt := Pt) m₁.1, m₁.2), none)) rfl,
      hL, trivial,
      fun g x hEq => by cases g <;> cases hEq; exact hN .tr (partyToBool P, ((lpubV (ℓ := ℓ) (Pt := Pt) m₁.1, m₁.2), none)) rfl⟩

private theorem simImplDF'Paper_step_sharedWF_df {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [SampleableType Pt] {ℓ w n q Δ qep : ℕ} {σ : Type}
    {impl : QueryImpl (unifSpec + Fig8DFG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit (sharedWF_df Pt ℓ w n q) impl Inv) (t : (Fig8DFG Pt ℓ).Domain)
    (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (s : σ) (hs : Inv s)
    {out : ((Fig8DFG Pt ℓ).Range t × CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) × σ}
    (hout : out ∈ support ((simulateQ impl
      ((simImplDF'Paper (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Δ qep (.inr t)).run st)).run s)) :
    sharedWF_df Pt ℓ w n q t out.1.1 ∧ Inv out.2 := by
  rcases t with (((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · change out ∈ support ((simulateQ impl ((simTransmitDF'Paper (St := Fig8St Pt) Δ qep (P, msg, r)).run st)).run s) at hout
    unfold simTransmitDF'Paper CryptoGames.SM.Construction.DeliverForge.transmitQueryDF at hout
    supp_norm [simulateQ_HasQuery_query]
    rename_i res s' hres hout'
    obtain ⟨hWF0, hs'⟩ := hFit.chal_fit (.inl (.inl (.inl (.inl (.inl (P, msg, none)))))) s hs (res, s') hres
    rcases res with _ | ct
    · supp_norm; exact ⟨sharedWF_df_dflt ℓ w n q _, hs'⟩
    · rcases hep : st.epMgmt Δ qep P false with _ | s₁ <;>
        (rw [hep] at hout'; dsimp only at hout'; supp_norm [StateT.run_set]
         exact ⟨sharedWF_df_tr_retag hWF0 (.inl (P, msg, r)), hs'⟩)
  · change out ∈ support ((simulateQ impl ((simChallDF'Paper (St := Fig8St Pt) Δ qep (P, m₀, m₁, r)).run st)).run s) at hout
    unfold simChallDF'Paper CryptoGames.SM.Construction.DeliverForge.transmitQueryDF at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    rcases hep : st.epMgmt Δ qep P false with _ | s₁
    · rw [hep] at hout; supp_norm; exact ⟨sharedWF_df_dflt ℓ w n q _, hs⟩
    · rw [hep] at hout
      by_cases hsc : !(s₁.safeCh Δ P)
      · simp only [hsc, ↓reduceIte] at hout; supp_norm; exact ⟨sharedWF_df_dflt ℓ w n q _, hs⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hout
        supp_norm [simulateQ_HasQuery_query]
        rename_i res s' hres _
        obtain ⟨hWF0, hs'⟩ := hFit.chal_fit (.inl (.inl (.inl (.inl (.inl (P, if st.b then m₁ else m₀, none)))))) s hs (res, s') hres
        rcases res with _ | ct
        · supp_norm; exact ⟨sharedWF_df_dflt ℓ w n q _, hs'⟩
        · supp_norm [StateT.run_set]; exact ⟨sharedWF_df_tr_retag hWF0 (.inr (P, m₀, m₁, r)), hs'⟩
  · change out ∈ support ((simulateQ impl ((simDeliverDF (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
      (Coins := BitVec 256) (P, c)).run st)).run s) at hout
    unfold simDeliverDF CryptoGames.SM.Construction.DeliverForge.deliverQueryDF at hout
    supp_norm [simulateQ_HasQuery_query]
    rename_i res s' hres hout'
    obtain ⟨hWF0, hs'⟩ := hFit.chal_fit (.inl (.inl (.inl (.inr (P, c))))) s hs (res, s') hres
    rcases res with _ | (_ | ⟨t', i', m⟩)
    · supp_solve
    · supp_solve
    · rcases hit : st.inTransit P.other c with _ | rec
      · rw [hit] at hout'; dsimp only at hout'; supp_solve [StateT.run_set]
      · rw [hit] at hout'; dsimp only at hout'; supp_norm [StateT.run_set]
        by_cases hch : st.chall.contains rec.pos <;> simp only [hch, Bool.false_eq_true, ↓reduceIte]
        · exact ⟨sharedWF_df_dl_clear_msg P c hWF0, hs'⟩
        · exact ⟨hWF0, hs'⟩
  · change out ∈ support ((simulateQ impl ((simInjectDF (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
      (Coins := BitVec 256) (P, c)).run st)).run s) at hout
    unfold simInjectDF CryptoGames.SM.Construction.DeliverForge.injectQueryDF at hout
    supp_norm [simulateQ_HasQuery_query]
    rename_i res s' hres _
    obtain ⟨hWF0, hs'⟩ := hFit.chal_fit (.inl (.inl (.inr (P, c)))) s hs (res, s') hres
    rcases res with _ | (_ | ⟨t', i', m⟩) <;> supp_solve
  · change out ∈ support ((simulateQ impl ((simCorrDFPaper (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
      (Coins := BitVec 256) (C := Fig8C Pt) P).run st)).run s) at hout
    unfold simCorrDFPaper CryptoGames.SM.Construction.DeliverForge.corrQueryDF at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    by_cases hca : !(st.corrAllowedPaper P)
    · simp only [hca, ↓reduceIte] at hout; supp_norm; exact ⟨sharedWF_df_dflt ℓ w n q _, hs⟩
    · simp only [hca, Bool.false_eq_true, ↓reduceIte] at hout
      supp_norm [simulateQ_HasQuery_query]
      rename_i res s' hres _
      obtain ⟨hWF0, hs'⟩ := hFit.chal_fit (.inl (.inr P)) s hs (res, s') hres
      rcases res with _ | stP <;> (simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] at *; supp_solve [StateT.run_set])
  · change out ∈ support ((simulateQ impl ((simDeliverForgeDF (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
      (Coins := BitVec 256) (P, c, c')).run st)).run s) at hout
    unfold simDeliverForgeDF CryptoGames.SM.Construction.DeliverForge.deliverForgeQuery at hout
    supp_norm [simulateQ_HasQuery_query]
    rename_i res s' hres _
    obtain ⟨hWF0, hs'⟩ := hFit.chal_fit (.inr (P, c, c')) s hs (res, s') hres
    rcases res with _ | (_ | ⟨t', i', m⟩) <;> supp_solve

/-- Default `sharedWF_df` witness on `(Fig8DFG Pt ℓ).Range t` (`default = none`). -/
theorem sharedWF_df_default {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (t : (Fig8DFG Pt ℓ).Domain) : sharedWF_df Pt ℓ w n q t default := by
  rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact sharedWF_df_dflt ℓ w n q _

private abbrev challSimProg (ℓ q qep : ℕ) (Pt : Type) [DecidableEq Pt] [SampleableType Pt] :=
  challSimDF'PaperProg (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
    (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit) (C := Fig8C Pt)
    (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
    (eqMsg := BEq.beq) (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
    (blank := CryptoGames.LibsignalSM.lBlank ℓ)
    (injOK := fun _ => true) (stOK := fun _ _ => true) (φ := fun _ => none)
    (stSort := .st) (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
    q (2 + 1) qep

private theorem dslRedWFit_challSimDF'PaperProg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt]
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) :
    DslRedWFit (sharedWF_df Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (challSimProg ℓ q qep Pt) := by
  refine DslRedWFit.of_stateInv (sharedWF_df_default ℓ w n q)
    (fun k v => CryptoGames.SM.MirrorBoundInv q k v) ?_ ?_
  · intro σ impl Inv hFit s₀ hs₀ p hp
    change p ∈ support ((simulateQ impl ((CryptoGames.SM.simInitCDF (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit) (C := Fig8C Pt)
        (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
        (eqMsg := BEq.beq) (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
        (blank := CryptoGames.LibsignalSM.lBlank ℓ)
        (injOK := fun _ => true) (stOK := fun _ _ => true) (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)).eval
      (Env.cons () .nil))).run s₀) at hp
    rw [CryptoGames.SM.simInitCDF_eval] at hp; supp_norm
    have hs₁ : Inv _ :=
      (support_simulateQ_liftP_inv hFit
        (fun u => liftM ((unifSpec + Fig8DFG Pt ℓ).query (.inl u))) (fun _ => rfl) ($ᵗ Bool)
        s₀ hs₀ _ ‹_›).2
    exact ⟨⟨by simp, by simp⟩, hs₁⟩
  · intro σ impl Inv hFit k _ t _ v s hv hs p hp
    have hClear := CryptoGames.SM.challSimDF'PaperProg_step_clearComp (Key := Unit) (St := Fig8St Pt)
      (St₂ := Unit) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
      (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
      (eqMsg := BEq.beq) (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
      (blank := CryptoGames.LibsignalSM.lBlank ℓ)
      (injOK := fun _ => true) (stOK := fun _ _ => true) (φ := fun _ => none) (stSort := .st)
      (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none) q (2 + 1) qep k rfl t v hv
    have hInvNext : CryptoGames.SM.MirrorBoundInv q k p.1.2 :=
      hClear.2 p.1 (mem_support_of_mem_support_simulateQ_run impl _ s hp)
    have hFstEq : Prod.fst <$> (((challSimProg ℓ q qep Pt).impl (.inr t)).run v) =
        Prod.fst <$> ((simImplDF'Paper (St := Fig8St Pt)
          (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt)
          (2 + 1) qep (.inr t)).run (CryptoGames.SM.mirrorDec v)) := by
      have h1 := congrArg (Functor.map Prod.fst) hClear.1
      have h2 := congrArg (Functor.map Prod.fst)
        (CryptoGames.SM.simImplDF'Paper_clearComp (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
          (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
          (C := Fig8C Pt) (stSort := .st) (2 + 1) qep t (CryptoGames.SM.mirrorDec v))
      simp only [Functor.map_map, CryptoGames.SM.clearCompImpl, StateT.run_mk] at h1 h2
      exact (by simpa [Prod.map_fst] using h1 : _ = _).trans (by simpa [Prod.map_fst] using h2.symm)
    have hMapMem : (p.1.1, p.2) ∈ support ((simulateQ impl
        (Prod.fst <$> (((challSimProg ℓ q qep Pt).impl (.inr t)).run v))).run s) := by
      rw [simulateQ_map, StateT.run_map, support_map]; exact ⟨p, hp, rfl⟩
    rw [hFstEq, simulateQ_map, StateT.run_map, support_map] at hMapMem
    obtain ⟨out, hout, houtEq⟩ := hMapMem
    obtain ⟨hWF, hs'⟩ := simImplDF'Paper_step_sharedWF_df hFit t _ s hs hout
    rw [congrArg Prod.fst houtEq] at hWF
    rw [congrArg Prod.snd houtEq] at hs'
    exact ⟨hWF, hInvNext, hs'⟩

/-- **Unconditional `DslRedWFit` for `R.challSimDF` on `v1SessionRedsHaltedClamped`** at
`WF.df = sharedWF_df Pt ℓ w n q`. -/
theorem v1SessionRedsHaltedClamped_challSimDF_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop) :
    DslRedWFit (sharedWF_df Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  have hRaw : ∀ qep0, DslRedWFit (sharedWF_df Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (v1SessionRedsHaltedRaw (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep0 q).challSimDF := fun qep0 => by
    rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [v1SessionRedsPaper, challSimDF'PaperAtomicProg]
    exact dslRedWFit_compileSmDFAtomic C Dh encPt encT (idsOf idA idB) lam
      (sharedWF_df_default ℓ w n q) _ fun _ => dslRedWFit_challSimDF'PaperProg Q_in
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hle : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle]
    exact hRaw qep
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle)]
    exact hRaw (q + 4)

/-- Concrete per-query predicate `Q₀` on `(Fig8DFG Pt ℓ).Domain` implied by
`(sessionClassesAbs Pt ℓ w n q).df`: encoded bit-length `≤ sessQueryMaxF8 ℓ n` and all `.nat`
leaves `< 2 ^ 60`. -/
@[expose] def dfQueryFit (Pt : Type) [BitCodec Pt] [SampleableType Pt] (ℓ n : ℕ)
    (t : (Fig8DFG Pt ℓ).Domain) : Prop :=
  (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n ∧
  natFieldsFit 60 (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t

/-- Every adversary `Z` in `(sessionClassesAbs Pt ℓ w n q).df` satisfies `AllGameQueries (dfQueryFit Pt ℓ n) Z`. -/
theorem allGameQueries_dfQueryFit_of_sessionClassesAbs {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n q : ℕ} {Z : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool}
    (hZ : (sessionClassesAbs Pt ℓ w n q).df Z) : AllGameQueries (dfQueryFit Pt ℓ n) Z := by
  have h1 : AllGameQueries (fun t => (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) Z :=
    fig8DFQueryFit_imp_allGameQueriesFit hZ.2.1
  have h2 : AllGameQueries (natFieldsFit 60 (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc) Z := hZ.2.2
  clear hZ
  induction Z using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind qy mx ih =>
    rcases qy with u | t
    · simp only [AllGameQueries, construct_query_bind] at h1 h2 ⊢
      exact fun v => ih v (h1 v) (h2 v)
    · simp only [AllGameQueries, construct_query_bind] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, fun y => ih y (h1.2 y) (h2.2 y)⟩

end ChallSimDF

end Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
