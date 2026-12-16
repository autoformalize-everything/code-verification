/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Binary.Nodes7003Common
public import BugInjection.Proofs.Binary.NodesShiftReadyCommon
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean4
import DyLeanLemmas.DY.Bytes.Basic
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Keygen Shift-Lift Helpers for `SignalMsgCanonicalMac` (`NodesHelper.lean`)

Provides:
1. `clean2_extraLeavesAndM3` and `clean4_extraLeavesAndM3`: kernel-certified
   `ShiftLiftMemo.ExtraLeavesDisjoint` + 4-way M3 DH-public-key disjointness for Call 2 (`bobStart`)
   and Call 4 (non-canonical Whisper `recv`).
2. `bobTrials_clean2_m2_own_sub` and `smExtraTermsReady`: `TrialCtxOk` and structural
   `ShiftTermReady IsDhSk7003` certificates for all Call-2 and Call-4 terms.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.TripleRatchet (RecvChain TRState kdfCk spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics ProtocolSetup TrialCtx VisEntry bobTrials concretizeDhPk gDhPk
   gamma gamma' node ofByteArray ownKeys plaintextTerms prefixTerms principalTerms randTerm
   setupPublic setupSecret storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch)
open DY.Libsignal.Composed.Refinement.Keygen (keygenLrKyberSeed keygenSpkSec)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (keygenSetup setup)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady shiftTermReady_computeMac shiftTermReady_concat shiftTermReady_createChain_dhPk
   shiftTermReady_kdfCk shiftTermReady_rand shiftTermReady_rand_32 shiftTermReady_spqrSend
   shiftTermReady_sym shiftTermReady_trMsgKeys shiftTermReady_trWire)
open BugInjection.Proofs.Binary.Nodes7003Common (IsDhSk7003 base7003TermsReady)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (setupPublic_0_bridge setupPublic_2_bridge)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval (withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_randTerm_nz gamma_dhPk_real gamma_randTerm_nz x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (bytesOf dhsBId)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq dhsBPure encMsg1Pure encMsg3Pure encSig1Pure encSig3Pure key0Pure
   key3Pure o1Pure pqMsg1Pure pqMsg3Pure stA0Pure stA1Pure stB1Pure stB1Pure_sid_eq stB2Pure
   tMut4M2Pure wire4MutPure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (bobTrials_clean2_exists p1Of plaintextTerms_visClean2 r0 sendTerms_visClean2 setupPublic_eq_r0
   setupSecret_eq_r0 storedSecrets_t6Clean storedStates_t6Clean t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac
  (plaintextTerms_visClean4 sendTerms_visClean4 storedSecrets_t8Clean storedStates_t8Clean
   t8Clean visClean4)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs
  (body3M2Bytes body4M2Bytes ck0Bytes cksA0Bytes cksA1Bytes cksB0Bytes cksB1Bytes coins1Bytes
   coins2Bytes ct1M2Bytes ct3M2Bytes dhsA0Bytes ek0Bytes encKey1Bytes encKey3Bytes ent0Bytes
   iv1Bytes iv3Bytes kyberCt0Bytes kyberSs0Bytes mac1M2Bytes mac3M2Bytes macKey1Bytes macKey3Bytes
   msg1M2Bytes pqrBytes pqMsg1Bytes pqMsg3Bytes pt1M2Bytes pt3M2Bytes rk0Bytes rk1Bytes rk2Bytes
   salt1Bytes salt3Bytes seedA0Bytes seedB0Bytes wire1M2Bytes wire3M2Bytes wire4M2Bytes)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers
  (CandEntry EntryCovered ListCovers listCovers_append)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval
  (coins_slice_props leBytes_eq_leBytesFast natBytes_eq_leBytesFast x25519_pub_facts)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2
  (CoversTerm HandshakeBundle aiCand aiTerms24 comparseSmallCands covers_concat covers_msgKeys
   covers_pqSecret covers_pts_nil covers_rand_nz covers_recvTailTerm_0_1 covers_recvTailTerm_1_2
   decEqCandEntry encKeyZ1Bytes gClean gClean_σ_facts ivBlockZ1Bytes listCovers_flatMap_cons
   listCovers_flatMap_nil listCovers_of_eq listCovers_subset listCovers_trStateProxyRoots_oneRecv
   litCand macKeyZ1Bytes macZ1Bytes mkHandshakeBundle pqSecretCands prkZ1Bytes ptCand shapeFnOf
   shape_tRnd_eq u32SmallBytesList)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps
  (aiTerms4 ckBB0Pure covers_dedup covers_trial_group dedupCands listCovers_dedup mkCall4Bundle
   msgMut4Pure whisperTrials_clean4_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint extraLeavesDisjoint_of_bytesBool shiftExtraLeavesBytesDisjointBool
   shiftExtraLeavesKg shiftPqxdhSerNameBytes)

/-! ## 1. `CandEntry` Extra-Leaves + M3 DH-Key Disjointness Bridge -/

@[expose] def smPkPairs : List (Fin 6 × Nat) :=
  [(0, 12), (1, 13), (2, 14), (3, 15), (4, 16), (5, 17)]

@[expose] def compPubFast (i : Fin 6) : HwBytes :=
  match i.val with
  | 0 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32
      0x6f70c3a23cdfd99e2f2fcd891a46c9b60277d75d5b9b32678f590412e87ce654
  | 1 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32
      0x39db4be71a22438b40690e54576b0595cef2ba17dcb76b9bfdfcbbe5e3f0a46f
  | 2 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32
      0x37fb2de762f64d0b08d8e5a2c0abbfe09c8485bbe6bf0d7eb2c4fb8e7d6043a9
  | 3 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32
      0x4191d00ca5dd02c28c8762756784ce34df71893c8f43045b330e89b246e2d794
  | 4 => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32
      0x5f76647da8f9eff37b43185e2b9537442e866cbb05f716eb3c69e9038c94c31d
  | _ => Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.leBytesFast 32
      0x1cd39fadc085052bd43f40d71f98ea8e78c6aff64bac6e587f231e78128fb958

private theorem compPubOfIdx_eq_fast (i : Fin 6) : compPubOfIdx i = compPubFast i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    dsimp only [compPubOfIdx, compPubFast]; exact leBytes_eq_leBytesFast _ _

@[expose] def smCheckAllAux (pkList : List (Fin 6 × Nat × HwBytes))
    (allC : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  let pkBytes := pkList.map (·.2.2)
  shiftExtraLeavesBytesDisjointBool
    (allC.map (·.bytes) ++ pkBytes)
    ((allC.filter (·.ai)).map (·.bytes) ++ pkBytes)
    anchorSfxs extraLeaves &&
  (pkList.all fun p =>
    allC.all fun c => (c.bytes != p.2.2) || (c.shapeTag == p.2.1)) &&
  (pkList.all fun p₁ => pkList.all fun p₂ =>
    (p₁.1 == p₂.1) || (p₁.2.2 != p₂.2.2))

@[expose] def smCheckAll (allC : List CandEntry) (anchorSfxs : List HwBytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  smCheckAllAux (smPkPairs.map fun p => (p.1, p.2, compPubFast p.1)) allC anchorSfxs extraLeaves

private theorem suffix_drop_eq_helper {α : Type} {a b : List α} (h : a <:+ b) :
    a.length ≤ b.length ∧ b.drop (b.length - a.length) = a := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  rw [show (p ++ a).length - a.length = p.length by simp, List.drop_left]

private theorem shape_dhPk_tRnd {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (ts : Nat) :
    (gamma' interp S g (dhPk (tRnd ts 32))).shape = dhPk (tRnd ts 32) := by
  change (gamma' interp S g ({ sk := tRnd ts 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).shape =
    dhPk (tRnd ts 32)
  unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeDhPk interp) (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)]
  dsimp only [gDhPk, concretizeDhPk, node]
  change dhPk (gamma' interp S g (randTerm ts 32)).shape = dhPk (tRnd ts 32)
  rw [gamma'_randTerm_nz interp S g (by decide)]; rfl

private theorem sm_dhSk_info {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {aiList : List DY.Bytes} (hReal : RealPrimsMatch interp') (hai : aiTerms24.IsPrefix aiList)
    {b : DY.Bytes} (hb : IsDhSk7003 b) :
    ∃ p ∈ smPkPairs, p.2 ≠ 0 ∧
      shapeFnOf interp' S0 gClean aiList p.2 = dhPk b ∧
      gamma interp' S0 gClean (dhPk b) = compPubFast p.1 := by
  have hmk : ∀ {idx : Fin 6} {k ts : Nat} {hk : k < aiTerms24.length} {skBs : HwBytes},
      (idx, k + 1) ∈ smPkPairs → aiTerms24[k]'hk = dhPk (tRnd ts 32) →
      gClean.σ ts 32 = skBs → skBs.length = 32 →
      x25519PubBytesFast skBs = compPubOfIdx idx →
      ∃ p ∈ smPkPairs, p.2 ≠ 0 ∧
        shapeFnOf interp' S0 gClean aiList p.2 = dhPk (tRnd ts 32) ∧
        gamma interp' S0 gClean (dhPk (tRnd ts 32)) = compPubFast p.1 := by
    intro idx k ts hk skBs hmem hai_k hσ hlen hpub
    obtain ⟨rest, h_eq⟩ := hai
    refine ⟨(idx, k + 1), hmem, Nat.succ_ne_zero k, ?_, ?_⟩
    · unfold shapeFnOf
      rw [Nat.add_sub_cancel, ← h_eq, List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
          hai_k]
      exact shape_dhPk_tRnd ts
    · have hgt : gamma interp' S0 gClean (tRnd ts 32) = skBs :=
        (gamma_randTerm_nz interp' S0 gClean (by decide)).trans hσ
      rw [gamma_dhPk_real S0 gClean hReal (hgt.symm ▸ hlen), hgt, hpub, compPubOfIdx_eq_fast]
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmk (idx := 0) (k := 11) (hk := by decide) (by simp [smPkPairs]) rfl
      gClean_σ_facts.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1 x25519_pub_facts.1
  · exact hmk (idx := 1) (k := 12) (hk := by decide) (by simp [smPkPairs]) rfl
      gClean_σ_facts.2.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.1 x25519_pub_facts.2.1
  · exact hmk (idx := 2) (k := 13) (hk := by decide) (by simp [smPkPairs]) rfl
      gClean_σ_facts.2.2.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.2 x25519_pub_facts.2.2.1
  · exact hmk (idx := 3) (k := 14) (hk := by decide) (by simp [smPkPairs]) rfl
      gClean_σ_facts.2.2.2.2.2.2.1 coins_slice_props.2.2.2.2.2.2.2.2.1 x25519_pub_facts.2.2.2.1
  · exact hmk (idx := 4) (k := 15) (hk := by decide) (by simp [smPkPairs]) rfl
      gClean_σ_facts.2.2.2.2.2.2.2.2.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.1 x25519_pub_facts.2.2.2.2.1
  · exact hmk (idx := 5) (k := 16) (hk := by decide) (by simp [smPkPairs]) rfl
      gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.1 coins_slice_props.2.2.2.2.2.1 x25519_pub_facts.2.2.2.2.2.1

abbrev ExtraLeavesAndM3Prop (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (tr : ExecTrace) (vis : List VisEntry) (newTerms : List DY.Bytes)
    (extraLeaves : List (Nat × Nat × HwBytes)) : Prop :=
  ExtraLeavesDisjoint interp r S gClean tr vis newTerms extraLeaves ∧
  (∀ b, IsDhSk7003 b →
    ∀ y ∈ ((prefixTerms r tr vis).flatMap (fun t => (gamma' interp S gClean t).memo)) ++
          (newTerms.flatMap (fun t => (gamma' interp S gClean t).memo)),
      y.2.2 = gamma interp S gClean (dhPk b) → y.2.1 = dhPk b) ∧
  (∀ b, IsDhSk7003 b → ∀ e ∈ extraLeaves,
    e.2.2 ≠ gamma interp S gClean (dhPk b)) ∧
  (∀ b, IsDhSk7003 b →
    let bs := gamma interp S gClean (dhPk b)
    (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 bs) ∧
    (∀ ls ∈ storedStates r tr,
      ¬ List.IsSuffix
        (gamma interp S gClean (stateAnchorPair ls).1 ++
         gamma interp S gClean (stateAnchorPair ls).2) bs) ∧
    bs.length ≠ 1 ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb)) ∧
  (∀ b₁ b₂, IsDhSk7003 b₁ → IsDhSk7003 b₂ →
    gamma interp S gClean (dhPk b₁) = gamma interp S gClean (dhPk b₂) → b₁ = b₂)

section CandSection

attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local irreducible] ByteSpecs.hmacWith
attribute [local irreducible] DY.Libsignal.Composed.Refinement.leBytes
attribute [local irreducible] Symbolic.BugInjection.natBytes
attribute [local instance 2000] decEqCandEntry

private theorem extraLeavesAndM3_of_smCandHsBool
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {tr0 : ExecTrace} {vis0 : List VisEntry}
    {sts : List (DY.PersistentLocalState.LocalState TRState)}
    {sends secrets visPts newTerms0 newPts0 aiList : List DY.Bytes}
    {newCs proxyCs : List CandEntry} {anchorSfxs : List HwBytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hReal : RealPrimsMatch interp') (hai : aiTerms24.IsPrefix aiList)
    (hsts : storedStates r0 tr0 = sts)
    (hsends : ((vis0.filter (·.kind == .send)).flatMap (·.terms)) = sends)
    (hsec : storedSecrets tr0 = secrets) (hpts : plaintextTerms vis0 = visPts)
    (hNew : ListCovers (visPts ++ newPts0) (shapeFnOf interp' S0 gClean aiList) newCs
      (newTerms0.flatMap fun t => (gamma' interp' S0 gClean t).memo))
    (hProxy : ListCovers (visPts ++ newPts0) (shapeFnOf interp' S0 gClean aiList) proxyCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts).flatMap
        fun t => (gamma' interp' S0 gClean t).memo))
    (hAnchors : ∀ ls ∈ sts,
      (gamma interp' S0 gClean (stateAnchorPair ls).1 ++
       gamma interp' S0 gClean (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : smCheckAll (dedupCands (newCs ++ proxyCs)) anchorSfxs extraLeaves = true) :
    ExtraLeavesAndM3Prop interp' r0 S0 tr0 vis0 newTerms0 extraLeaves := by
  let allCs := dedupCands (newCs ++ proxyCs)
  let sf := shapeFnOf interp' S0 gClean aiList
  have hNewAll : ListCovers (visPts ++ newPts0) sf allCs
      (newTerms0.flatMap fun t => (gamma' interp' S0 gClean t).memo) :=
    listCovers_dedup (listCovers_subset (fun _ hc => List.mem_append_left _ hc) hNew)
  have hProxyAll : ListCovers (visPts ++ newPts0) sf allCs
      ((sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts).flatMap
        fun t => (gamma' interp' S0 gClean t).memo) :=
    listCovers_dedup (listCovers_subset (fun _ hc => List.mem_append_right _ hc) hProxy)
  unfold smCheckAll smCheckAllAux at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hDisj, hTagEq⟩, hPkInj⟩ := hb
  let pkList : List (Fin 6 × Nat × HwBytes) := smPkPairs.map fun p => (p.1, p.2, compPubFast p.1)
  have hmem_pk : ∀ {p}, p ∈ smPkPairs → (p.1, p.2, compPubFast p.1) ∈ pkList :=
    fun hp => List.mem_map.mpr ⟨_, hp, rfl⟩
  have hmem_pkB : ∀ {p}, p ∈ smPkPairs → compPubFast p.1 ∈ pkList.map (·.2.2) :=
    fun hp => List.mem_map.mpr ⟨_, hmem_pk hp, rfl⟩
  have hProxyMem : ∀ {t y}, t ∈ sends ++ sts.flatMap trStateProxyRoots ++ secrets ++ visPts →
      y ∈ (gamma' interp' S0 gClean t).memo →
      y.2.2 ∈ allCs.map (·.bytes) ++ pkList.map (·.2.2) := fun ht hy =>
    let ⟨c, hc, hcov⟩ := hProxyAll _ (List.mem_flatMap.mpr ⟨_, ht, hy⟩)
    List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, hcov.1⟩)
  have hExDisj : ExtraLeavesDisjoint interp' r0 S0 gClean tr0 vis0 newTerms0 extraLeaves := by
    refine extraLeavesDisjoint_of_bytesBool ?_ ?_ ?_ ?_ ?_ hDisj
    · intro y hy; obtain ⟨c, hc, hcov⟩ := hNewAll y hy
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, hcov.1⟩), fun hinj =>
        List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hcov.2.1 hinj⟩, hcov.1⟩)⟩
    · intro t ht y hy; rw [hsends] at ht; exact hProxyMem (by simp [ht]) hy
    · intro ls hls; rw [hsts] at hls
      exact ⟨fun p hp y hy => hProxyMem (by simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩))) hy,
        hAnchors ls hls⟩
    · intro t ht y hy; rw [hsec] at ht; exact Or.inl (hProxyMem (by simp [ht]) hy)
    · intro t ht y hy; rw [hpts] at ht; exact hProxyMem (by simp [ht]) hy
  unfold shiftExtraLeavesBytesDisjointBool at hDisj
  simp only [Bool.and_eq_true] at hDisj
  obtain ⟨⟨⟨⟨hExAll, _⟩, _⟩, _⟩, hInjEx⟩ := hDisj
  have hNotSuf : ∀ {a b : HwBytes}, (!(decide (a.length ≤ b.length) && (b.drop (b.length - a.length) == a))) = true →
      ¬ List.IsSuffix a b := fun h hsub => by
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq_helper hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact h hdrop
  have hPkNoBad : ∀ p ∈ smPkPairs,
      (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 (compPubFast p.1)) ∧
      (∀ ls ∈ storedStates r0 tr0,
        ¬ List.IsSuffix
          (gamma interp' S0 gClean (stateAnchorPair ls).1 ++
           gamma interp' S0 gClean (stateAnchorPair ls).2) (compPubFast p.1)) ∧
      (compPubFast p.1).length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, compPubFast p.1 ≠ lb) := by
    intro p hp
    have h1 := List.all_eq_true.mp hInjEx _ (List.mem_append_right _ (hmem_pkB hp))
    simp only [Bool.and_eq_true] at h1
    exact ⟨fun e he => hNotSuf (List.all_eq_true.mp h1.1.1.1 e he),
      fun ls hls => hNotSuf (List.all_eq_true.mp h1.1.1.2 _ (hAnchors ls (hsts ▸ hls))),
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  have hCovToShape : ∀ p ∈ smPkPairs, p.2 ≠ 0 → ∀ {b : DY.Bytes}, sf p.2 = dhPk b →
      ∀ {y : DY.Bytes × DY.Bytes × HwBytes}, (∃ c ∈ allCs, EntryCovered (visPts ++ newPts0) sf c y) →
      y.2.2 = compPubFast p.1 → y.2.1 = dhPk b := by
    intro p hp hp2 b hsf y ⟨c, hc, hcov⟩ hyb
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hTagEq _ (hmem_pk hp)) c hc
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hchk
    rcases hchk with hne | htag
    · exact absurd (hcov.1.trans hyb) hne
    · have hsh := hcov.2.2.1 (htag ▸ hp2); rw [htag, hsf] at hsh; exact hsh
  refine ⟨hExDisj, ?_, ?_, ?_, ?_⟩
  · intro b hb y hy hyb
    obtain ⟨p, hp, hp2, hsf, hgam⟩ := sm_dhSk_info hReal hai hb
    rw [hgam] at hyb
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      rw [hsends, hsts, hsec, hpts] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
      · exact hCovToShape p hp hp2 hsf (hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [hsnd], hmy⟩)) hyb
      · rcases serialize_localTR_memo interp' S0 gClean ls hmy with ⟨q, hq, hmq⟩ | ⟨_, hsfx⟩
        · exact hCovToShape p hp hp2 hsf (hProxyAll y (List.mem_flatMap.mpr ⟨q, by
            simp only [List.mem_append, List.mem_flatMap]
            exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hq⟩)), hmq⟩)) hyb
        · rw [hyb] at hsfx; exact absurd hsfx ((hPkNoBad p hp).2.1 ls (hsts ▸ hls))
      · exact hCovToShape p hp hp2 hsf (hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [hsc], hmy⟩)) hyb
      · exact hCovToShape p hp hp2 hsf (hProxyAll y (List.mem_flatMap.mpr ⟨t, by simp [hpt], hmy⟩)) hyb
    · exact hCovToShape p hp hp2 hsf (hNewAll y hy_new) hyb
  · intro b hb e he
    obtain ⟨p, hp, _, _, hgam⟩ := sm_dhSk_info hReal hai hb; rw [hgam]
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) _
      (List.mem_append_right _ (hmem_pkB hp)))
  · intro b hb
    obtain ⟨p, hp, _, _, hgam⟩ := sm_dhSk_info hReal hai hb
    dsimp only; rw [hgam]; exact hPkNoBad p hp
  · intro b₁ b₂ hb₁ hb₂ hgam
    obtain ⟨p₁, hp₁, _, hsf₁, hgam₁⟩ := sm_dhSk_info hReal hai hb₁
    obtain ⟨p₂, hp₂, _, hsf₂, hgam₂⟩ := sm_dhSk_info hReal hai hb₂
    rw [hgam₁, hgam₂] at hgam
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hPkInj _ (hmem_pk hp₁)) _ (hmem_pk hp₂)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    rcases hchk with heq1 | hne
    · have hp_eq : p₁ = p₂ := by
        simp only [smPkPairs, List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hp₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (simp at heq1)
      subst hp_eq
      have hdh : dhPk b₁ = dhPk b₂ := hsf₁.symm.trans hsf₂
      change ({ sk := b₁ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack =
        ({ sk := b₂ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack at hdh
      exact congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hdh)
    · exact absurd hgam hne

private theorem sm_extraLeaves_forced
    (allCs : List CandEntry) (anchorSfxs : List HwBytes)
    (h :
      (forceListBV8 keygenSetup.coinsA fun cA =>
       forceListBV8 keygenSetup.coinsB fun cB =>
       forceListBV8 (keygenLrKyberSeed cB) fun b0 =>
       forceListBV8 (keygenSpkSec cA) fun b1 =>
       forceListBV8 (keygenLrKyberSeed cA) fun b2 =>
       forceListBV8 (compPubFast 0) fun pk0 =>
       forceListBV8 (compPubFast 1) fun pk1 =>
       forceListBV8 (compPubFast 2) fun pk2 =>
       forceListBV8 (compPubFast 3) fun pk3 =>
       forceListBV8 (compPubFast 4) fun pk4 =>
       forceListBV8 (compPubFast 5) fun pk5 =>
       withForcedList allCs [] fun allC =>
       smCheckAllAux
         [(0, 12, pk0), (1, 13, pk1), (2, 14, pk2), (3, 15, pk3), (4, 16, pk4), (5, 17, pk5)]
         allC anchorSfxs [(16, 64, b0), (22, 32, b1), (28, 64, b2)]) = true) :
    smCheckAll allCs anchorSfxs (shiftExtraLeavesKg keygenSetup false) = true := by
  simp only [forceListBV8_eq, withForcedList_eq, List.reverse_nil, List.nil_append] at h
  exact h

/-! ## 2. Shared Secret & Alice-State `ListCovers` Helpers -/

private abbrev pqSecrets4Sm : List DY.Bytes :=
  [DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState)]

private abbrev cAInitSm : RecvChain :=
  { ratchetKey := dhPk (tRnd 10 32), chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }

private abbrev pqSecrets4Cands : List CandEntry :=
  pqSecretCands [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] false false setup.aliceId [aiCand 1 setup.aliceId] ++
  (pqSecretCands [0x62#8, 0x6f#8, 0x62#8] false false setup.bobId [aiCand 2 setup.bobId] ++
   (pqSecretCands [0x62#8, 0x6f#8, 0x62#8] false true setup.spk [aiCand 3 setup.spk] ++
    (pqSecretCands [0x62#8, 0x6f#8, 0x62#8] true false (fillFresh 16 64) [aiCand 4 (fillFresh 16 64)] ++ [])))

private theorem covers_pqSecrets4_sm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts aiList : List DY.Bytes} (hai : aiTerms24.IsPrefix aiList) :
    ListCovers (pts ++ []) (shapeFnOf interp S gClean aiList) pqSecrets4Cands
      (pqSecrets4Sm.flatMap fun t => (gamma' interp S gClean t).memo) := by
  let sf := shapeFnOf interp S gClean aiList
  have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
      k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1) := by
    intro k hk _; obtain ⟨_, h_eq⟩ := hai
    unfold sf shapeFnOf
    rw [Nat.add_sub_cancel, ← h_eq, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hc_alice : ofByteArray "alice".toUTF8 = [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] := by
    simp [String.toUTF8_eq_toByteArray]; decide
  have hc_bob : ofByteArray "bob".toUTF8 = [0x62#8, 0x6f#8, 0x62#8] := by
    simp [String.toUTF8_eq_toByteArray]; decide
  have mkR := fun {k ts sz : Nat} (hk : k < aiTerms24.length) (hts : aiTerms24[k]'hk = tRnd ts sz)
      (hsz : sz ≠ 0) {bs : HwBytes} (hσ : gClean.σ ts sz = bs) =>
    covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := k + 1) (isPt := false) hsz hσ
      (fun _ => shape_tRnd_eq hsz (hts ▸ hget24 k hk (Nat.succ_ne_zero k))) (fun h => Bool.noConfusion h)
  exact listCovers_flatMap_cons
      (covers_pqSecret (pts := pts ++ []) ⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩
        [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] setup.aliceId _ hc_alice (by decide)
        (mkR (k := 0) (by decide) rfl (by decide) gClean_σ_facts.1)) <|
    listCovers_flatMap_cons
      (covers_pqSecret (pts := pts ++ []) ⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩
        [0x62#8, 0x6f#8, 0x62#8] setup.bobId _ hc_bob (by decide)
        (mkR (k := 1) (by decide) rfl (by decide) gClean_σ_facts.2.1)) <|
    listCovers_flatMap_cons
      (covers_pqSecret (pts := pts ++ []) ⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩
        [0x62#8, 0x6f#8, 0x62#8] setup.spk _ hc_bob (by decide)
        (mkR (k := 2) (by decide) rfl (by decide) gClean_σ_facts.2.2.1)) <|
    listCovers_flatMap_cons
      (covers_pqSecret (pts := pts ++ []) ⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩
        [0x62#8, 0x6f#8, 0x62#8] (fillFresh 16 64) _ hc_bob (by decide)
        (mkR (k := 3) (by decide) rfl (by decide) gClean_σ_facts.2.2.2.2.1)) <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf

private theorem covers_aliceStates2_sm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts aiList : List DY.Bytes}
    (hb : HandshakeBundle interp S pts (shapeFnOf interp S gClean aiList)) :
    let sf := shapeFnOf interp S gClean aiList
    let csSidA := litCand (compPubOfIdx 4 ++ rk0Bytes) :: (hb.csPk4 ++ hb.csRk0)
    let csA0 := hb.csIk0s ++ hb.csIk1s ++ hb.csRk1 ++ hb.csDhsA ++ hb.csCksA0 ++ csSidA ++
      hb.csStA0Spqr ++ hb.csPk2 ++ hb.csCk0 ++ comparseSmallCands
    let csA1 := hb.csIk0s ++ hb.csIk1s ++ hb.csRk1 ++ hb.csDhsA ++ hb.csCksA1 ++ csSidA ++
      hb.csStA1Spqr ++ hb.csPk2 ++ hb.csCk0 ++ comparseSmallCands
    CoversTerm interp S gClean (pts ++ []) sf (compPubOfIdx 4 ++ rk0Bytes) csSidA stA0Pure.sid ∧
    ListCovers (pts ++ []) sf csA0
      ((trStateProxyRoots (⟨"alice", stA0Pure⟩ : DY.PersistentLocalState.LocalState TRState)).flatMap
        fun t => (gamma' interp S gClean t).memo) ∧
    ListCovers (pts ++ []) sf csA1
      ((trStateProxyRoots (⟨"alice", stA1Pure 64⟩ : DY.PersistentLocalState.LocalState TRState)).flatMap
        fun t => (gamma' interp S gClean t).memo) ∧
    (∃ uA ∈ u32SmallBytesList,
      gamma interp S gClean cAInitSm.chainKey ++ gamma interp S gClean (recvTailTerm cAInitSm) =
        ck0Bytes ++ (uA ++ [1#8, 0#8])) := by
  dsimp only
  let sf := shapeFnOf interp S gClean aiList
  have hcSidA := covers_concat (pts := pts ++ []) (covers_pts_nil hb.cPk4) (covers_pts_nil hb.cRk0) rfl
  obtain ⟨htailA, uA, huA_mem, huA_gam⟩ := covers_recvTailTerm_0_1
    (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) cAInitSm rfl rfl
  refine ⟨hcSidA,
    listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
      "alice" stA0Pure cAInitSm (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
      (covers_pts_nil hb.cIk0s) (covers_pts_nil hb.cIk1s) (covers_pts_nil hb.cRk1)
      (covers_pts_nil hb.cDhsA) (covers_pts_nil hb.cCksA0) hcSidA
      (covers_pts_nil hb.cStA0Spqr) (covers_pts_nil hb.cPk2) (covers_pts_nil hb.cCk0) htailA,
    listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
      "alice" (stA1Pure 64) cAInitSm
      (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) rfl
      (covers_pts_nil hb.cIk0s) (covers_pts_nil hb.cIk1s) (covers_pts_nil hb.cRk1)
      (covers_pts_nil hb.cDhsA) (covers_pts_nil hb.cCksA1) hcSidA
      (covers_pts_nil hb.cStA1Spqr) (covers_pts_nil hb.cPk2) (covers_pts_nil hb.cCk0) htailA,
    ⟨uA, huA_mem, by dsimp only [cAInitSm]; rw [hb.cCk0.1, huA_gam]⟩⟩

/-! ## 3. Call-2 (`bobStart`) & Call-4 (Whisper) `ExtraLeavesDisjoint` + M3 Certificates -/

theorem clean2_extraLeavesAndM3 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    let newTerms :=
      [(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        (bobTrials r (t6Clean 64) (p1Of true) (xClean 64) (encSig1Pure 64).2).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2)
    ExtraLeavesAndM3Prop iw.1 r S (t6Clean 64) (visClean2 64) newTerms
      (shiftExtraLeavesKg keygenSetup false) := by
  dsimp only
  let interp := iw.1
  have hc : ExternContractsHoldCli interp := hFits.1.2.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  obtain ⟨own, htrials⟩ := bobTrials_clean2_exists ha hbob hopk (t6Clean 64) true 64
  rw [htrials]
  let pts := [tRnd 31 32]
  let sf := shapeFnOf interp S gClean aiTerms24
  let hb := mkHandshakeBundle hc hReal hSpqr hkpk (pts := pts) (aiList := aiTerms24)
    List.mem_cons_self ⟨[], List.append_nil _⟩
  let rPt := ptCand 8 pt1M2Bytes
  have hget7 : (gamma' interp S gClean (aiTerms24[7]'(by decide))).shape = sf 8 := by
    unfold sf shapeFnOf; rfl
  have hcPt : CoversTerm interp S gClean pts sf pt1M2Bytes [rPt] (tRnd 31 32) :=
    covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
      (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1
      (fun _ => shape_tRnd_eq (by decide) hget7) (fun _ => List.mem_cons_self)
  have hsecs_cov := covers_pqSecrets4_sm (interp := interp) (S := S) (pts := pts)
    (aiList := aiTerms24) ⟨[], List.append_nil _⟩
  obtain ⟨_, hstA0_cov, hstA1_cov, uA, huA_mem, huA_gam⟩ := covers_aliceStates2_sm hb
  let anchorSfxs2 : List HwBytes := u32SmallBytesList.map (fun u => ck0Bytes ++ (u ++ [1#8, 0#8]))
  have hanc0 : gamma interp S gClean (stateAnchorPair ⟨"alice", stA0Pure⟩).1 ++
      gamma interp S gClean (stateAnchorPair ⟨"alice", stA0Pure⟩).2 ∈ anchorSfxs2 :=
    huA_gam.symm ▸ List.mem_map_of_mem huA_mem
  let newCs2 : List CandEntry :=
    hb.csEk ++ hb.csCtKem ++ hb.csOut1 ++ hb.csRk0 ++ hb.csCk0 ++ hb.csPqr ++
    hb.csCksA0 ++ hb.csCksA1 ++ hb.csZCk1 ++ hb.csZMk1 ++ hb.csZIv1 ++ hb.csZMac1 ++
    hb.csCk1 ++ hb.csMk1 ++ hb.csIv1 ++ hb.csMac1 ++ [rPt]
  have hnew_cov : ListCovers (pts ++ []) sf newCs2
      (([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        ([{ peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
            extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr, stA0Pure.cks, (stA1Pure 64).cks],
            ownSalts := own, seed? := some (kdfCk stA0Pure.cks).2 }] : List TrialCtx).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2)).flatMap
        fun t => (gamma' interp S gClean t).memo) := by
    intro x hx; obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have hsub : ∀ {bs cs t'}, (∀ c ∈ cs, c ∈ newCs2) →
        CoversTerm interp S gClean pts sf bs cs t' → x ∈ (gamma' interp S gClean t').memo →
        ∃ c ∈ newCs2, EntryCovered (pts ++ []) sf c x := fun hs hc' hm =>
      listCovers_subset hs (covers_pts_nil hc').2 x hm
    simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | hdec | rfl | rfl | rfl | rfl | hdec
    all_goals first
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cEk hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cCtKem hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cOut1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cRk0 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cCk0 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cPqr hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cCksA0 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cCksA1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cZCk1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cZMk1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cZIv1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cZMac1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cCk1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cMk1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cIv1 hxt
      | exact hsub (fun _ hc => by simp [newCs2, hc]) hb.cMac1 hxt
      | (rw [symDec_symEnc_mem_eq hdec] at hxt
         exact hsub (fun _ hc => by simp [newCs2, hc]) hcPt hxt)
  have hsends_cov :=
    listCovers_flatMap_cons (covers_pts_nil hb.cEk) <|
    listCovers_flatMap_cons (covers_pts_nil hb.cCtKem) <|
    listCovers_flatMap_cons (covers_pts_nil hb.cOut1) <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hsts_cov := listCovers_of_eq
    (ys := (([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots).flatMap
      fun t => (gamma' interp S gClean t).memo)
    (listCovers_append hstA0_cov hstA1_cov)
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append])
  have hproxy_cov := listCovers_of_eq
    (ys := (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64] ++
        ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
        pqSecrets4Sm ++ [tRnd 31 32]).flatMap fun t => (gamma' interp S gClean t).memo))
    (listCovers_append (listCovers_append (listCovers_append hsends_cov hsts_cov) hsecs_cov)
      (listCovers_flatMap_cons (covers_pts_nil hcPt) (listCovers_flatMap_nil interp S gClean (pts ++ []) sf)))
    (by simp only [List.flatMap_append])
  refine extraLeavesAndM3_of_smCandHsBool hReal ⟨[], List.append_nil _⟩
    (storedStates_t6Clean ha hbob hopk 64) (sendTerms_visClean2 64)
    (storedSecrets_t6Clean 64) (plaintextTerms_visClean2 64)
    hnew_cov hproxy_cov
    (fun ls hls => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl <;> exact hanc0)
    ?_
  refine sm_extraLeaves_forced _ _ ?_
  dsimp only [newCs2, anchorSfxs2, rPt, hb, mkHandshakeBundle, covers_msgKeys, pqSecrets4Cands,
    prkZ1Bytes, encKeyZ1Bytes, macKeyZ1Bytes, ivBlockZ1Bytes, macZ1Bytes,
    keygenSetup, setup, compPubOfIdx, ek0Bytes, ent0Bytes, dhsA0Bytes, kyberCt0Bytes, kyberSs0Bytes,
    rk0Bytes, ck0Bytes, pqrBytes, rk1Bytes, cksA0Bytes, seedA0Bytes, cksA1Bytes,
    salt1Bytes, pqMsg1Bytes, encKey1Bytes, macKey1Bytes, iv1Bytes, ct1M2Bytes, wire1M2Bytes,
    mac1M2Bytes, msg1M2Bytes, pt1M2Bytes, coins1Bytes]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
  rfl_kernel

theorem clean4_extraLeavesAndM3 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    let newTerms :=
      tMut4M2Pure 64 0 ::
        (whisperTrials iw.1 r S gClean (t8Clean 64 0) msgMut4Pure).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure)
    ExtraLeavesAndM3Prop iw.1 r S (t8Clean 64 0) (visClean4 64 0) newTerms
      (shiftExtraLeavesKg keygenSetup false) := by
  dsimp only
  let interp := iw.1
  have hc : ExternContractsHoldCli interp := hFits.1.2.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  rw [whisperTrials_clean4_real hFits hSpqr hkpk]
  let pts := [tRnd 31 32, tRnd 47 32]
  let sf := shapeFnOf interp S gClean aiTerms4
  let b4 := mkCall4Bundle hc hReal hSpqr hkpk
  have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
      k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1) := by
    intro k hk _; unfold sf shapeFnOf aiTerms4
    rw [Nat.add_sub_cancel, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hcPt1 : CoversTerm interp S gClean (pts ++ []) sf pt1M2Bytes [ptCand 8 pt1M2Bytes] (tRnd 31 32) :=
    covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 7 (by decide) (by decide)))
      (fun _ => List.mem_cons_self)
  have hcPt3 : CoversTerm interp S gClean (pts ++ []) sf pt3M2Bytes [ptCand 11 pt3M2Bytes] (tRnd 47 32) :=
    covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 11) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.2
      (fun _ => shape_tRnd_eq (by decide) (hget24 10 (by decide) (by decide)))
      (fun _ => List.mem_cons_of_mem _ List.mem_cons_self)
  let newCs : List CandEntry :=
    b4.csTMut4 ++ b4.csCksB0 ++ b4.csCksB1 ++ b4.csCkBB0 ++ b4.csCksBB1 ++
    b4.csCk3 ++ b4.csMk3 ++ b4.csIv3 ++ b4.csMac4K3A ++ [ptCand 11 pt3M2Bytes] ++ b4.csTrialsOther
  have hnew_cov : ListCovers (pts ++ []) sf newCs
      (((tMut4M2Pure 64 0) ::
        ([ { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
             extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
             ownSalts := ownKeys r (t8Clean 64 0) stA0Pure msgMut4Pure,
             seed? := some (kdfCk (stB1Pure 64).cks).2 },
           { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
             extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
             ownSalts := ownKeys r (t8Clean 64 0) (stA1Pure 64) msgMut4Pure,
             seed? := some (kdfCk (stB1Pure 64).cks).2 },
           { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
             extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
             ownSalts := ownKeys r (t8Clean 64 0) (stB1Pure 64) msgMut4Pure,
             seed? := some (kdfCk ckBB0Pure).2 },
           { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
             extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
             ownSalts := ownKeys r (t8Clean 64 0) (stB2Pure 64 0) msgMut4Pure,
             seed? := some (kdfCk ckBB0Pure).2 } ] : List TrialCtx).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure)).flatMap
        fun t => (gamma' interp S gClean t).memo) := by
    intro x hx; obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have hsub : ∀ {bs cs t'}, (∀ c ∈ cs, c ∈ newCs) →
        CoversTerm interp S gClean (pts ++ []) sf bs cs t' → x ∈ (gamma' interp S gClean t').memo →
        ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c x := fun hs hc' hm =>
      listCovers_subset hs hc'.2 x hm
    have hpt3_sub : ∀ y ∈ (gamma' interp S gClean (tRnd 47 32)).memo,
        ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c y :=
      fun y hy => listCovers_subset
        (fun c hc => by rw [List.mem_singleton.mp hc]; simp [newCs]) hcPt3.2 y hy
    rcases List.mem_cons.mp ht with rfl | ht_trials
    · exact hsub (fun _ hc => by simp [newCs, hc]) b4.cTMut4 hxt
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ht_trials
      have hdisj :
          (∃ own, t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
              extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
              ownSalts := own, seed? := some (kdfCk (stB1Pure 64).cks).2 }) ∨
          (∃ own, t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
              extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
              ownSalts := own, seed? := some (kdfCk ckBB0Pure).2 }) := by
        rcases ht_trials with h | h | h | h
        · exact Or.inl ⟨_, h⟩
        · exact Or.inl ⟨_, h⟩
        · exact Or.inr ⟨_, h⟩
        · exact Or.inr ⟨_, h⟩
      rcases hdisj with ⟨_, h⟩ | ⟨_, h⟩ <;>
        (dsimp only [trialTerms, msgMut4Pure] at h
         simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
           List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with rfl | rfl | rfl | rfl | rfl | rfl | hdec | rfl | rfl | rfl | rfl | hdec |
           rfl | rfl | rfl | rfl | hdec
         all_goals first
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cCksB0 hxt
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cCksB1 hxt
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cCkBB0 hxt
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cCksBB1 hxt
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cCk3 hxt
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cMk3 hxt
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cIv3 hxt
           | exact hsub (fun _ hc => by simp [newCs, hc]) b4.cMac4K3A hxt
           | (rw [symDec_symEnc_mem_eq hdec] at hxt; exact hpt3_sub x hxt)
           | exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cTrialsOther x
               (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩))
  have hsecs_cov := covers_pqSecrets4_sm (interp := interp) (S := S) (pts := pts)
    (aiList := aiTerms4) ⟨_, rfl⟩
  obtain ⟨hcSidA, hstA0_cov, hstA1_cov, uA, huA_mem, huA_gam⟩ := covers_aliceStates2_sm b4.hb
  have hcSidB1 := (stB1Pure_sid_eq (cl₁ := 64)).symm ▸ hcSidA
  have hcCB'_ck := (cB'Pure_chainKey_eq 64).symm ▸ covers_pts_nil b4.hb.cCksA1
  obtain ⟨htailB, uB, huB_mem, huB_gam⟩ := covers_recvTailTerm_1_2
    (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) (cB'Pure 64) rfl rfl
  have hstB1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "bob" (stB1Pure 64) (cB'Pure 64)
    (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.cRk2)
    (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB0) hcSidB1
    (covers_pts_nil b4.cStB1Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
  have hstB2_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
    "bob" (stB2Pure 64 0) (cB'Pure 64)
    (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
    (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.cRk2)
    (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB1) hcSidB1
    (covers_pts_nil b4.cStB2Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
  have hsends_cov := listCovers_dedup <|
    listCovers_flatMap_cons (covers_pts_nil b4.hb.cEk) <|
    listCovers_flatMap_cons (covers_pts_nil b4.hb.cCtKem) <|
    listCovers_flatMap_cons (covers_dedup (covers_pts_nil b4.hb.cOut1)) <|
    listCovers_flatMap_cons (covers_pts_nil b4.cOut3) <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hsts_cov := listCovers_of_eq
    (ys := (([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩,
          ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots).flatMap
        fun t => (gamma' interp S gClean t).memo)
    (listCovers_append (listCovers_dedup hstA0_cov)
      (listCovers_append (listCovers_dedup hstA1_cov)
        (listCovers_append (listCovers_dedup hstB1_cov) (listCovers_dedup hstB2_cov))))
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append])
  have hpts_cov := listCovers_flatMap_cons hcPt1 <| listCovers_flatMap_cons hcPt3 <|
    listCovers_flatMap_nil interp S gClean (pts ++ []) sf
  have hproxy_cov := listCovers_of_eq
    (ys := (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64, encMsg3Pure 64 0] ++
        ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩,
          ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
        pqSecrets4Sm ++ [tRnd 31 32, tRnd 47 32]).flatMap fun t => (gamma' interp S gClean t).memo))
    (listCovers_append (listCovers_append (listCovers_append hsends_cov hsts_cov) hsecs_cov) hpts_cov)
    (by simp only [List.flatMap_append])
  let anchorSfxs4 : List HwBytes :=
    u32SmallBytesList.map (fun u => ck0Bytes ++ (u ++ [1#8, 0#8])) ++
    u32SmallBytesList.map (fun u => cksA1Bytes ++ (u ++ [1#8, 1#8, 0#8]))
  have hancA : gamma interp S gClean cAInitSm.chainKey ++ gamma interp S gClean (recvTailTerm cAInitSm) ∈
      anchorSfxs4 := huA_gam.symm ▸ List.mem_append_left _ (List.mem_map_of_mem huA_mem)
  have hancB : gamma interp S gClean (cB'Pure 64).chainKey ++
      gamma interp S gClean (recvTailTerm (cB'Pure 64)) ∈ anchorSfxs4 := by
    rw [hcCB'_ck.1, huB_gam]; exact List.mem_append_right _ (List.mem_map_of_mem huB_mem)
  refine extraLeavesAndM3_of_smCandHsBool hReal ⟨_, rfl⟩
    (storedStates_t8Clean ha hbob hopk 64 0) (sendTerms_visClean4 64 0)
    (storedSecrets_t8Clean 64 0) (plaintextTerms_visClean4 64 0)
    (listCovers_dedup hnew_cov) (listCovers_dedup hproxy_cov)
    (fun ls hls => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl <;> first | exact hancA | exact hancB)
    ?_
  refine sm_extraLeaves_forced _ _ ?_
  dsimp only [newCs, anchorSfxs4, b4, mkCall4Bundle, mkHandshakeBundle, pqSecrets4Cands,
    covers_trial_group, covers_msgKeys,
    prkZ1Bytes, encKeyZ1Bytes, macKeyZ1Bytes, ivBlockZ1Bytes, macZ1Bytes,
    keygenSetup, setup, compPubOfIdx, bytesOf, dhsBId, ek0Bytes, ent0Bytes, dhsA0Bytes, kyberCt0Bytes,
    kyberSs0Bytes, rk0Bytes, ck0Bytes, pqrBytes, rk1Bytes, cksA0Bytes, seedA0Bytes,
    cksA1Bytes, salt1Bytes, pqMsg1Bytes, encKey1Bytes, macKey1Bytes, iv1Bytes, ct1M2Bytes,
    wire1M2Bytes, mac1M2Bytes, msg1M2Bytes, pt1M2Bytes, coins1Bytes, coins2Bytes,
    rk2Bytes, cksB0Bytes, cksB1Bytes, seedB0Bytes, salt3Bytes, encKey3Bytes, macKey3Bytes,
    iv3Bytes, pqMsg3Bytes, ct3M2Bytes, wire3M2Bytes, mac3M2Bytes, body3M2Bytes, wire4M2Bytes,
    body4M2Bytes, pt3M2Bytes]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
  rfl_kernel

end CandSection

/-! ## 4. Call-2 `ownSalts` Extraction & Structural `ShiftTermReady IsDhSk7003` -/

theorem bobTrials_clean2_m2_own_sub {r : ProtocolSetup}
    (ha : r.alice = "alice") (hbob : r.bob = "bob") (hopk : r.withOpk = false)
    {own : List DY.Bytes}
    (htrials : bobTrials r (t6Clean 64) (p1Of true) (xClean 64) (encSig1Pure 64).2 =
      [{ peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
         extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr, stA0Pure.cks, (stA1Pure 64).cks],
         ownSalts := own, seed? := some (kdfCk stA0Pure.cks).2 }]) :
    ∀ u ∈ own, u = key0Pure := by
  have hbt := htrials.symm
  unfold bobTrials
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm at hbt
  have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq r0 (by decide)
  have hsec := fun k => show setupSecret r0 k = _ by unfold setupSecret; rw [hsr]
  rw [show (p1Of true).preKeyId = none by decide +kernel,
      setupSecret_eq_r0 ha hbob hopk 1, setupSecret_eq_r0 ha hbob hopk 2,
      setupSecret_eq_r0 ha hbob hopk 4, setupPublic_eq_r0 ha hbob hopk 0,
      setupPublic_eq_r0 ha hbob hopk 2, setupPublic_0_bridge r0 (by decide),
      setupPublic_2_bridge r0 (by decide)] at hbt
  dsimp only at hbt
  rw [show setupSecret r0 1 = tRnd 5 32 from hsec 1,
      show setupSecret r0 2 = tRnd 10 32 from hsec 2,
      show setupSecret r0 4 = tRnd 16 64 from hsec 4] at hbt
  have hss : (DY.Libsignal.PQXDH.errToOption
      (DY.PQKem.kemDecap (tRnd 16 64) (xClean 64).ct)).getD
      (DY.PQKem.kemRejKey (tRnd 16 64) (xClean 64).ct) =
      (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2 := by
    change (DY.Libsignal.PQXDH.errToOption
      (DY.PQKem.kemDecap (tRnd 16 64) (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).1)).getD _ = _
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.kemDecap_kemEncap]; rfl
  have hkeys : pqxdhKdf (pqxdhIkm
      (agree (dhPk (randTerm 0 32)) (tRnd 10 32)) (agree (xClean 64).ek (tRnd 5 32))
      (agree (xClean 64).ek (tRnd 10 32)) (Option.map (fun x => agree (xClean 64).ek x) none)
      (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2) = o1Pure.keys := by
    dsimp only [xClean, o1Pure, Option.map_none, DY.Libsignal.PQXDH.aliceAgreement]
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (randTerm 0 32) (tRnd 10 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 5 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 10 32)]
    rfl
  rw [hss, hkeys, show (encSig1Pure 64).2.ratchetKey = dhPk (tRnd 24 32) from rfl,
      congrArg Prod.snd
        (Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o1Pure.keys.rk (tRnd 24 32) (tRnd 10 32))] at hbt
  split at hbt
  · cases hbt
  · have hcmk : DY.Libsignal.TripleRatchet.consumeMessageKey
        { ratchetKey := dhPk (tRnd 24 32),
          chainKey := (DY.Libsignal.TripleRatchet.createChain o1Pure.keys.rk (dhPk (tRnd 10 32)) (tRnd 24 32)).2,
          index := 0, rIdx := 2 }
        (encSig1Pure 64).2.counter =
        some ((kdfCk stA0Pure.cks).2,
          { ratchetKey := dhPk (tRnd 24 32), chainKey := (stA1Pure 64).cks, index := 1, rIdx := 2 }) := rfl
    rw [hcmk] at hbt; dsimp only at hbt
    injection hbt with hctx_eq
    have hown_eq := congrArg TrialCtx.ownSalts hctx_eq
    dsimp only at hown_eq; subst hown_eq
    intro u hu
    rw [show DY.Libsignal.PQXDH.Refinement.preKeySpqrIndex (p1Of true) = 1 by decide +kernel] at hu
    dsimp only [DY.Spqr.spqrRecv, DY.Spqr.spqrInit] at hu
    split at hu
    · cases hu
    · rw [DY.BytesView.view_pack] at hu
      dsimp only [DY.Spqr.spqrParamsDir?, spqrB2A, DY.Spqr.encodeSpqrDirectionParams] at hu
      erw [DY.Literal.bytesToLiteral_literalToBytes] at hu
      dsimp only [DY.Spqr.Direction.toByte, DY.Spqr.Direction.flip, ↓reduceIte,
        Option.map, Option.toList] at hu
      exact List.mem_singleton.mp hu

structure SmExtraTermsReady : Prop where
  key3 : ShiftTermReady IsDhSk7003 (key3Pure 64 0)
  pqMsg3 : ShiftTermReady IsDhSk7003 (pqMsg3Pure 64 0)
  stB2Cks : ShiftTermReady IsDhSk7003 (stB2Pure 64 0).cks
  stB2Spqr : ShiftTermReady IsDhSk7003 (stB2Pure 64 0).spqr
  seedB0 : ShiftTermReady IsDhSk7003 (kdfCk (stB1Pure 64).cks).2
  encMsg3 : ShiftTermReady IsDhSk7003 (encMsg3Pure 64 0)
  wire4Mut : ShiftTermReady IsDhSk7003 (wire4MutPure 64 0)
  tMut4 : ShiftTermReady IsDhSk7003 (tMut4M2Pure 64 0)
  ckBB0 : ShiftTermReady IsDhSk7003 ckBB0Pure
  ckBB1 : ShiftTermReady IsDhSk7003 (kdfCk ckBB0Pure).1
  seedBB0 : ShiftTermReady IsDhSk7003 (kdfCk ckBB0Pure).2

theorem smExtraTermsReady : SmExtraTermsReady := by
  have tr := base7003TermsReady
  have hr38 : ShiftTermReady IsDhSk7003 (tRnd 38 32) := shiftTermReady_rand_32 38
  have hr47 : ShiftTermReady IsDhSk7003 (tRnd 47 32) := shiftTermReady_rand_32 47
  have hr48 : ShiftTermReady IsDhSk7003 (tRnd 48 0) := shiftTermReady_rand (Or.inl rfl) (by omega)
  have hP38 : IsDhSk7003 (tRnd 38 32) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hT38 := (transparent_randTerm 38 32).mpr (by decide)
  have ⟨hstB2Spqr, hkey3, hpqMsg3⟩ := shiftTermReady_spqrSend tr.stB1Spqr hr48
  have ⟨hstB2Cks, hseedB0⟩ := shiftTermReady_kdfCk tr.stB1Cks
  have ⟨hb0Ck, hb0Mk, hb0Iv⟩ := shiftTermReady_trMsgKeys hkey3 hseedB0
  have hct3 : ShiftTermReady IsDhSk7003 (encSig3Pure 64 0).ciphertext :=
    shiftTermReady_sym hb0Ck hb0Iv hr47
  have hwire3 : ShiftTermReady IsDhSk7003 (encSig3Pure 64 0).wire :=
    shiftTermReady_trWire tr.pk5 hct3 hpqMsg3
  have hmac3 : ShiftTermReady IsDhSk7003 (encSig3Pure 64 0).mac :=
    shiftTermReady_computeMac hb0Mk tr.stA0PeerIk tr.stA0MyIk hwire3
  have hwire4Mut : ShiftTermReady IsDhSk7003 (wire4MutPure 64 0) :=
    shiftTermReady_trWire tr.pk5 hct3 hpqMsg3
  have ⟨_, hckBB0⟩ := shiftTermReady_createChain_dhPk tr.stB1Rk hr38 hr38 hT38 hT38 hP38 hP38
  have ⟨hckBB1, hseedBB0⟩ := shiftTermReady_kdfCk hckBB0
  exact {
    key3 := hkey3, pqMsg3 := hpqMsg3, stB2Cks := hstB2Cks, stB2Spqr := hstB2Spqr,
    seedB0 := hseedB0, encMsg3 := shiftTermReady_concat hwire3 hmac3,
    wire4Mut := hwire4Mut, tMut4 := shiftTermReady_concat hwire4Mut hmac3,
    ckBB0 := hckBB0, ckBB1 := hckBB1, seedBB0 := hseedBB0
  }

end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesHelper
