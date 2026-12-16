/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits

/-!
# Pre-Evaluated DAG Certificates and Shared Memo-Collision Bridge for `Cheval26SmallSubgroupHighBitCli`

Reuses the sharded concrete 3-call DAG byte literals from `SyntheticZeroBaseKeyPqxdh.Dag38*`
and provides the shared `not_memoCollisionOn_ms'_of_candHsBool` bridge used by real-primitive
3-call disproofs.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 2000000

namespace Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (forceListBV8 forceListBV8_eq leBytesFast withForcedNat withForcedNat_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
  (compKyberCt0Lit compKyberCt0_eq pk0Fast_eq pk0Lit pkEkFast_eq pkEkLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38WireLits (sentWireInnerLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA (ck0Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (coreSingleCands38Lit encHmacLit tailDagCands38Lit)
open Symbolic.Swarm.CREF
open Symbolic.Swarm.COMPOSED.CompTrace

private theorem leBytes_eq_leBytesFast :
    ∀ (n w : Nat), DY.Libsignal.Composed.Refinement.leBytes n w = leBytesFast n w
  | 0, _ => rfl
  | n + 1, w => by
    unfold DY.Libsignal.Composed.Refinement.leBytes leBytesFast
    rw [withForcedNat_eq, withForcedNat_eq, leBytes_eq_leBytesFast n]
    have hmod : BitVec.ofNat 8 (w % 256) = BitVec.ofNat 8 w := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_mod_of_dvd]
    change BitVec.ofNat 8 w :: leBytesFast n (w / 256) =
      BitVec.ofNat 8 (w % 256) :: leBytesFast n (w / 256)
    rw [hmod]

private def variantBytes1Fast (b : HwBytes) : HwBytes :=
  forceListBV8 b fun bs =>
  if bs.length = 32 then
    withForcedNat (DY.Libsignal.Composed.Refinement.x25519UCoord bs + 2 ^ 255) fun w =>
    leBytesFast 32 w
  else bs

private theorem variantBytes_one_eq_fast (b : HwBytes) :
    variantBytes b 1 = variantBytes1Fast b := by
  unfold variantBytes variantBytes1Fast
  rw [forceListBV8_eq]
  by_cases hlen : b.length = 32
  · have hdiv : ¬ ((1 : Fin 4).val / 2 = 1 ∧
        DY.Libsignal.Composed.Refinement.x25519UCoord b + DY.X25519.p25519 < 2 ^ 255) :=
      fun ⟨h, _⟩ => nomatch h
    have hmod : (1 : Fin 4).val % 2 = 1 := rfl
    simp only [hlen, hdiv, hmod, ↓reduceIte, withForcedNat_eq, leBytes_eq_leBytesFast]
  · simp only [hlen, ↓reduceIte]

@[expose] def pkEkVar1Lit : HwBytes :=
  [0xab#8, 0xbb#8, 0x90#8, 0x4f#8, 0x2c#8, 0x8f#8, 0x86#8, 0xf7#8,
   0x13#8, 0x32#8, 0xb8#8, 0x05#8, 0x93#8, 0x13#8, 0xb1#8, 0xa1#8,
   0xcb#8, 0xad#8, 0x7b#8, 0x33#8, 0x2d#8, 0x85#8, 0x92#8, 0x7b#8,
   0x48#8, 0x5e#8, 0x5b#8, 0x0e#8, 0x10#8, 0x49#8, 0xc3#8, 0xcd#8]

theorem variantBytes_pkEkFast_eq : variantBytes pkEkFast 1 = pkEkVar1Lit := by
  rw [pkEkFast_eq, variantBytes_one_eq_fast]
  rfl_kernel

private theorem encOutFast_eq_lit :
    encOutFast = sentWireInnerLit ++ encHmacLit.take 8 :=
  congrArg
    (fun l => ((l.drop 43).headD
      { shapeTag := 0, ai := false, isPt := false, bytes := [] }).bytes)
    Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.allDagCands38_eq

theorem hbSetup_plausible :
    Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup.Plausible := by
  decide +kernel

theorem sameSetupAsHB_hb :
    SameSetupAsHB Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup where
  hopk := rfl
  haliceId := rfl
  hbobId := rfl
  hspk := rfl
  hkyberPk := leBytes_eq_leBytesFast 1568 _
  hkyberSk := congrArg (List.drop 1) (leBytes_eq_leBytesFast 3169 _)
  hregIdA := rfl
  hspkId := rfl
  hkpkId := rfl

@[expose] def hbExtraCs : List CandEntry :=
  [{ shapeTag := 0, ai := false, isPt := false, bytes := pkEkVar1Lit }]

private theorem noCandHs_lit :
    noCandCollisionHsBool
      ((coreSingleCands38Lit ++ tailDagCands38Lit) ++ hbExtraCs)
      (coreSingleCands38Lit ++ tailDagCands38Lit)
      (anchorSfxs38Of ck0Lit) = true := by
  rfl_kernel

theorem noCandHs_hb :
    noCandCollisionHsBool (allDagCands38 ++ hbExtraCs) allDagCands38 anchorSfxs38 = true := by
  rw [Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.anchorSfxs38_eq]
  exact noCandHs_lit

private theorem check_innerWireCanonical_hbFast :
    CompRPlantWire.checkInnerWireCanonicalAt 0 CompSmallSubgroupTrace.highBitWireFast = true := by
  rfl_kernel

private def checkHighBitFields (w : HwBytes) : Bool :=
  match parsePreKeyWire w with
  | none => false
  | some p =>
    decide (p.baseKey.take 33 ≠ ecKey pkEkLit) &&
    decide (p.baseKey.take 33 = ecKey pkEkVar1Lit) &&
    decide (p.version = 4) &&
    decide (p.signedPreKeyId =
      Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId) &&
    decide (p.kyberPreKeyId =
      some Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId) &&
    decide (p.identityKey.take 33 = ecKey pk0Lit) &&
    decide (p.preKeyId = none) &&
    decide (p.kyberCiphertext = some (kyberKey compKyberCt0Lit)) &&
    decide (p.message = sentWireInnerLit ++ encHmacLit.take 8) &&
    decide (spqrIdx p = 1)

private theorem checkHighBitFields_hbFast :
    checkHighBitFields CompSmallSubgroupTrace.highBitWireFast = true := by
  rfl_kernel

theorem highBitWireBytes_fields :
    ∃ p : PreKeyFields,
      parsePreKeyWire CompSmallSubgroupTrace.highBitWireBytes = some p ∧
      CompRFaithfulInner.InnerWireCanonical p ∧
      p.baseKey.take 33 ≠ ecKey pkEkFast ∧
      p.baseKey.take 33 = ecKey pkEkVar1Lit ∧
      p.version = 4 ∧
      p.signedPreKeyId =
        Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId ∧
      p.kyberPreKeyId =
        some Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId ∧
      p.identityKey.take 33 = ecKey pk0Fast ∧
      p.preKeyId = none ∧
      p.kyberCiphertext = some (kyberKey compKyberCt0) ∧
      p.message = encOutFast ∧
      spqrIdx p = 1 := by
  obtain ⟨p, hp, hcan⟩ :=
    (CompRPlantWire.innerWireCanonical_of_check check_innerWireCanonical_hbFast).1
  have hf := checkHighBitFields_hbFast
  unfold checkHighBitFields at hf
  simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbk_ne, hbk_var⟩, hver⟩, hspkId⟩, hkpkId⟩, hik⟩, hopk⟩, hkct⟩, hmsg⟩, hidx⟩ := hf
  rw [← pkEkFast_eq] at hbk_ne
  rw [← pk0Fast_eq] at hik
  rw [← compKyberCt0_eq] at hkct
  rw [← encOutFast_eq_lit] at hmsg
  refine ⟨p, ?_, hcan, hbk_ne, hbk_var, hver, hspkId, hkpkId, hik, hopk, hkct, hmsg, hidx⟩
  rw [CompSmallSubgroupTrace.highBitWireBytes_eq]
  exact hp

theorem hbC2Msg_canon :
    ImplTrace.checkCanonicalPreKey ImplTrace.hbC2Msg = true := by rfl_kernel

theorem hbC2Msg_stdinBounded :
    ImplTrace.checkRecvStdinBounded ImplTrace.hbC2Msg = true := by rfl_kernel

/-- Shared 3-call split-trace memo-collision discharge from `noCandCollisionHsBool`. -/
theorem not_memoCollisionOn_ms'_of_candHsBool
    {w : PQXDHSpqrSetup}
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat}
    {extraCs : List CandEntry} {newTerms : List DY.Bytes}
    (hw : SameSetupAsHB w)
    (hfit : CliSetupMatchesRealPinned w iw r)
    (hSpqr : RealSpqrSemantics S)
    (hns₀ : ∀ m ∈ pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post,
      m.isSetup = false)
    (hreach₀ : (runTraceMoves r
      (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)).Reachable
      DY.Libsignal.Composed.reachability)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvAlice.iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob
        (CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
          (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    (hpins : RealCoins38 iw.1 S g (runMoves pre (setupTrace r)).1
      (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
        (runMoves pre (setupTrace r)).1)).1 cl)
    (hNew : ∀ t ∈ newTerms,
      ListCovers
        ([randTerm ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1).length 32])
        (shapeFn38 iw.1 S g (runMoves pre (setupTrace r)).1
          (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1 cl)
        (allDagCands38 ++ extraCs)
        (gamma' iw.1 S g t).memo)
    (hb' : noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let ms' := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post
    ¬ MemoCollisionOn iw.1 r S g (fun u => u.AttackerKnows (runTraceMoves r ms'))
        (runTraceMoves r ms') (runVis r ms') newTerms [] := by
  intro tr₁ m₀ tr₂ ms'
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hA : r.alice = "alice" := hfit.2.2.1
  have hB : r.bob = "bob" := hfit.2.2.2
  have hopk : r.withOpk = false := by
    have h := hfit.1.1.2.1
    rw [hw.hopk] at h
    exact h
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
    CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl (tr₂.length + 2)
      (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
  have htr_eq := CompRVariantFree38.runTrace_split38_swap_eq r pre mid post m₀ r.alice
    (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))
  have hns' : ∀ m ∈ ms', m.isSetup = false := by
    intro m hm
    simp only [ms', List.mem_append, List.mem_cons] at hm
    rcases hm with (hm_pre | rfl | hm_mid) | rfl | hm_post
    · exact hns₀ m (by simp [hm_pre])
    · exact hns₀ m₀ (by simp [m₀])
    · exact hns₀ m (by simp [hm_mid])
    · rfl
    · exact hns₀ m (by simp [hm_post])
  have hreach' : (runTraceMoves r ms').Reachable DY.Libsignal.Composed.reachability :=
    htr_eq ▸ hreach₀
  have ho_canon := canonicalOut_eq_iniAliceOut hNe tr₁
  have hstA_canon := canonicalStA_eq_iniAliceStartState hNe hB tr₁
  have hsts : ∀ ls ∈ storedStates r (runTraceMoves r ms'),
      ls ∈ ([⟨"alice", canonicalStA tr₁⟩,
             ⟨"alice", CompPrefixInvEnc.encSt tr₂ (canonicalStA tr₁) cl⟩] :
        List (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
    intro ls hls
    rcases CompRVariantFree38.storedStates_split38_cases rfl hpre hmid hpost' hm₀ hls with h1 | h2
    · rw [h1]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA hstA_canon).symm ▸
        List.mem_cons_self
    · rw [h2]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA
        (congrArg (fun s => CompPrefixInvEnc.encSt tr₂ s cl) hstA_canon)).symm ▸
        List.mem_cons_of_mem _ List.mem_cons_self
  have hsends : ∀ t ∈ ((runVis r ms').filter (·.kind == .send)).flatMap (·.terms),
      t ∈ proxyRoots38 tr₁ tr₂ cl := by
    intro t ht
    obtain ⟨v, hv_f, htv⟩ := List.mem_flatMap.mp ht
    obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f
    rcases CompRVariantFree38.send_terms_split38_mem hNe rfl hpre hmid hpost' hm₀
        hv_mem (beq_iff_eq.mp hv_k) htv with rfl | rfl | rfl
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · have henc_eq : CompPrefixInvEnc.encOut tr₂
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) =
        CompPrefixInvEnc.encOut tr₂ (canonicalStA tr₁) cl (tr₂.length + 2) :=
        congrArg (fun s => CompPrefixInvEnc.encOut tr₂ s cl (tr₂.length + 2)) hstA_canon
      rw [henc_eq]; dsimp only [proxyRoots38]; simp
  have hpts : plaintextTerms (runVis r ms') = [randTerm tr₂.length 32] := by
    unfold plaintextTerms
    have henc : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
        CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8)
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) :=
      CompRVariantFree38.encrypt_next_split38_eq _ hm₀ hmid rfl
    rw [CompRVariantFree38.runVis_split38_eq hNe hpre hmid hpost',
        CompRVariantFree38.aliceStart_vis_eq, CompRVariantFree38.encrypt_vis_eq, henc,
        List.filter_append]
    have hf0 : ((aliceVis tr₁ (m₀.next tr₁) hb).take shown).filter (·.kind == .pt) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp only [beq_iff_eq]
      rcases Symbolic.Swarm.CREF.xpl_aliceVis_kind (List.mem_of_mem_take hv) with hk | hk <;>
        (rw [hk]; decide)
    rw [hf0, List.nil_append]
    unfold encVis encSend
    rw [CompPrefixInvFresh.newRandoms_encNextTr, CompPrefixInvEnc.lastSent_encNextTr]
    have hcl_bne : (cl != 0) = true := bne_iff_ne.mpr hpins.hcl
    simp [encDraws, hcl_bne, rngEntry]; rfl
  exact not_memoCollisionOn_of_candHsBool_subset (newPts := [])
    hsts (fun _ hls => trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ cl hls) hsends
    (storedSecrets_sub_proxyRoots38 tr₁ tr₂ cl hNe hopk hA hB hns' hreach')
    hpts (by intro t ht; rcases List.mem_singleton.mp ht with rfl; dsimp only [proxyRoots38]; simp)
    (by simpa using listCovers_flatMap_of_forall hNew)
    (listCovers_proxyRoots38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    (anchors_mem_anchorSfxs38 hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    hb'

end Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
