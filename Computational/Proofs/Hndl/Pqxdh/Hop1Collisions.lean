/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.PrimSimBase
import ProofLib.Solvers

/-!
# Hop 0 → Hop 1: Eager Table Pre-Sampling and Static Collision Bounds

Proves `hop1_hndl_bound`: transports `KeyInd1KeyHndlAdvantage S P A` to the static-collision-free
KEM hybrid `hndlKemHybridExp S P 0 A` via eager pre-sampling of `(kemKeys, ekSks, kemCoins)` and
static union bounds on PQSPK PK, ephemeral EC, and honest KEM ciphertext collisions.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Pqxdh.Hop1Collisions

open OracleComp OracleSpec
open SignalPqxdh (AcceptKeysInput Bytes CryptoWellFormedPrimitivesδ HandshakeHdr
  KemDeltaCorrect KeyIndAdversary KeyIndInitiatorEntry KeyIndQuery KeyIndResponse
  KeyIndState Model.acceptKeys PreKeyBundleInput Primitives PrincipalEntry SessionId Setup
  SpkBundleEntry WellFormedKemδ buildSecrets checkAndMarkKyberBaseKeySeen encodeEC encodeKEM
  findHonestPrincipal isKeyIndSessionTestable kemHonestExchangeFails keyIndSpec koskBundleOk
  koskSenderOk kyberPkLen pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal recordKeyIndResp
  registerAdvKey resolveSigPk runKeyIndInitiate sampleBytes32 sampleCoins32 sampleKemKeyGen
  sampleRandom64 sampleScalar32)
open scoped ENNReal
open Computational.Proofs.GameHop.Rnd (evalDist_bind_congr_of_mem_support
  evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.GameHop.Swap (SlotM)
open Computational.Proofs.GameHop.Swap.SlotM (SlotComp getSlot getSlot_run_some getSlot_run_none)
open Computational.Proofs.Hndl.Pqxdh.Defs (KemIndCca KeyInd1KeyHndlAdvantage
  allTestedCleanHndl pairFlatIdx pqxdhKeyInd1KeyHndlExp pqxdhKeyIndImpl1KeyHndl
  sendNoOpkFlatIdx sendOpkFlatIdx sendSlotIdx sendSlotIdx_inj spkFlatIdx spkFlatIdx_inj)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (boolBias_abort_or_le ctCollAdv
  evalDist_bind_true_eq_wp evalDist_pure_true_eq_ite evalDist_sampleFinVec_eval
  evalDist_sampleFinVec_pair evalDist_sampleFinVec_split_at
  evalDist_slotComp_simulateQ_eager_eq_lazy length_of_mem_support_sampleCoins32
  length_of_mem_support_sampleScalar32 pr_exists_fin_le pr_exists_pair_lt_fin_le
  pr_kemCt_goodColl_le sampleFinVec sampleFinVec_support)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlTables acceptKeysPreChecks
  acceptKeys_isSome_eq_preChecks badHndlTable findHonestBundleIdx findHonestCtSlotBelow_zero
  hasCtCollision hasCtCollision_eq_true_iff hasEkCollision hasEkCollision_eq_true_iff
  hasPkCollision hasPkCollision_eq_true_iff hndlKemHybridExp hndlKemHybridExpCore
  hndlKemHybridExpCoreAt hndlKemHybridImpl hndlKemHybridInitiate kemCtAt kemEncAt
  pairFlatIdx_pairUnflat pairUnflat pairUnflat_pairFlatIdx sampleHndlTables)
open Computational.Proofs.Hndl.Pqxdh.PrimSimBase (EkVecFn KemKeysFn PairVecFn
  evalDistEq_bind_bind_swap evalDistEq_bind_const evalDistEq_of_eq finishInitiateProb
  finishInitiateProb_eq_stateT_match finishInitiateProb_state_props
  mem_support_recordKeyIndResp stateT_run_ite)

/-! ## 1. General state-invariant congruence and eager-vector pre-sampling -/

private theorem evalDistEq_simulateQ_stateT_congr_of_inv {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {σ α : Type} (Inv : σ → Prop) (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s, Inv s → (impl₁ t).run s =ᵈ (impl₂ t).run s)
    (hpres : ∀ t s, Inv s → ∀ p ∈ support ((impl₁ t).run s), Inv p.2)
    (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀) :
    (simulateQ impl₁ oa).run s₀ =ᵈ (simulateQ impl₂ oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure _ => simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    exact (evalDistEq_bind_right_of_mem_support _ fun p hp =>
      ih p.1 p.2 (hpres t s₀ hs₀ p hp)).trans ((hstep t s₀ hs₀).bind_left _)

private theorem evalDistEq_simulateQ_slot_some_eq {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {κ σ α : Type} (Inv : σ → Prop) (x : κ)
    (stepSlot : QueryImpl spec (StateT σ (SlotM κ)))
    (stepEager : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s, Inv s → ((stepSlot t).run s).run (some x) =ᵈ (fun p => (p, some x)) <$> ((stepEager t).run s))
    (hpres : ∀ t s, Inv s → ∀ p ∈ support ((stepEager t).run s), Inv p.2)
    (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀) :
    ((simulateQ stepSlot oa).run s₀).run' (some x) =ᵈ (simulateQ stepEager oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, StateT.run'_eq]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, StateT.run'_eq, map_bind]
    change (((stepSlot t).run s₀).run (some x) >>= fun a =>
        ((simulateQ stepSlot (k a.1.1)).run a.1.2).run' a.2) =ᵈ
      ((stepEager t).run s₀ >>= fun p => (simulateQ stepEager (k p.1)).run p.2)
    refine ((hstep t s₀ hs₀).bind_left _).trans ?_
    rw [bind_map_left]
    exact evalDistEq_bind_right_of_mem_support _ fun p hp => ih p.1 p.2 (hpres t s₀ hs₀ p hp)

private theorem evalDistEq_simulateQ_slot_lazy_eq {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {κ σ α : Type} (Good : σ → Option κ → Prop)
    (stepSlot : QueryImpl spec (StateT σ (SlotM κ)))
    (stepLazy : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s slot, Good s slot → Prod.fst <$> (((stepSlot t).run s).run slot) =ᵈ (stepLazy t).run s)
    (hpres : ∀ t s slot, Good s slot → ∀ y ∈ support (((stepSlot t).run s).run slot), Good y.1.2 y.2)
    (oa : OracleComp spec α) (s₀ : σ) (slot₀ : Option κ) (hGood₀ : Good s₀ slot₀) :
    ((simulateQ stepSlot oa).run s₀).run' slot₀ =ᵈ (simulateQ stepLazy oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing s₀ slot₀ with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, StateT.run'_eq]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, StateT.run'_eq, map_bind]
    change ((((stepSlot t).run s₀).run slot₀) >>= fun y =>
        ((simulateQ stepSlot (k y.1.1)).run y.1.2).run' y.2) =ᵈ
      ((stepLazy t).run s₀ >>= fun p => (simulateQ stepLazy (k p.1)).run p.2)
    refine (evalDistEq_bind_right_of_mem_support _ fun y hy =>
      ih y.1.1 y.1.2 y.2 (hpres t s₀ slot₀ hGood₀ y hy)).trans ?_
    rw [show ((((stepSlot t).run s₀).run slot₀) >>= fun y => (simulateQ stepLazy (k y.1.1)).run y.1.2) =
        ((Prod.fst <$> (((stepSlot t).run s₀).run slot₀)) >>= fun p => (simulateQ stepLazy (k p.1)).run p.2) by
      rw [bind_map_left]]
    exact (hstep t s₀ slot₀ hGood₀).bind_left _

/-- General finite-vector eager-vs-lazy pre-sampling equivalence over `sampleFinVec n samp`. -/
private theorem evalDist_eagerVec_eq_lazy {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {κ σ α β : Type} [MeasurableSpace β] {n : ℕ}
    (samp : ProbComp κ) (PVal : κ → Prop) (hSampVal : ∀ x ∈ support samp, PVal x)
    (Inv : σ → Prop) (used : σ → Fin n → Bool)
    (stepWith : ℕ → (Fin n → κ) → QueryImpl spec (StateT σ ProbComp))
    (stepSlot : (m : ℕ) → m < n → (Fin n → κ) → QueryImpl spec (StateT σ (SlotM κ)))
    (hSlotComp : ∀ m (hm : m < n) f t s, (∀ i, PVal (f i)) → SlotComp samp ((stepSlot m hm f t).run s))
    (hEagerStep : ∀ m (hm : m < n) f x t s, (∀ i, PVal (f i)) → PVal x → Inv s →
      ((stepSlot m hm f t).run s).run (some x) =ᵈ
        (fun p => (p, some x)) <$> ((stepWith (m + 1) (Function.update f ⟨m, hm⟩ x) t).run s))
    (hEagerPres : ∀ m f t s, (∀ i, PVal (f i)) → Inv s → ∀ p ∈ support ((stepWith m f t).run s), Inv p.2)
    (hLazyStep : ∀ m (hm : m < n) f t s slot, (∀ i, PVal (f i)) → Inv s →
      (used s ⟨m, hm⟩ = false → slot = none) →
      Prod.fst <$> (((stepSlot m hm f t).run s).run slot) =ᵈ (stepWith m f t).run s)
    (hLazyPres : ∀ m (hm : m < n) f t s slot, (∀ i, PVal (f i)) → Inv s →
      (used s ⟨m, hm⟩ = false → slot = none) →
      ∀ y ∈ support (((stepSlot m hm f t).run s).run slot),
        Inv y.1.2 ∧ (used y.1.2 ⟨m, hm⟩ = false → y.2 = none))
    (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀) (g : α × σ → ProbComp β) :
    ∀ m, m ≤ n →
      𝒟[sampleFinVec n samp >>= fun f => (simulateQ (stepWith m f) oa).run s₀ >>= g] =
        𝒟[sampleFinVec n samp >>= fun f => (simulateQ (stepWith 0 f) oa).run s₀ >>= g] := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : m < n := Nat.lt_of_succ_le hm
    let i₀ : Fin n := ⟨m, hlt⟩
    rw [((evalDist_sampleFinVec_split_at samp i₀).bind_left
        (fun f => (simulateQ (stepWith (m + 1) f) oa).run s₀ >>= g)).evalDist_eq]
    simp only [bind_assoc, pure_bind]
    rw [OracleComp.evalDist_bind_bind_swap samp (sampleFinVec n samp)]
    trans 𝒟[sampleFinVec n samp >>= fun f => (simulateQ (stepWith m f) oa).run s₀ >>= g]
    · refine evalDist_bind_congr_of_mem_support _ _ _ fun f hf => ?_
      have hfVal : ∀ i, PVal (f i) := sampleFinVec_support hSampVal f hf
      have heager : 𝒟[samp >>= fun x => (simulateQ (stepWith (m + 1) (Function.update f i₀ x)) oa).run s₀ >>= g] =
          𝒟[samp >>= fun x => ((simulateQ (stepSlot m hlt f) oa).run s₀).run' (some x) >>= g] :=
        evalDist_bind_congr_of_mem_support _ _ _ fun x hx =>
          ((evalDistEq_simulateQ_slot_some_eq Inv x (stepSlot m hlt f)
            (stepWith (m + 1) (Function.update f i₀ x))
            (fun t s hs => hEagerStep m hlt f x t s hfVal (hSampVal x hx) hs)
            (fun t s hs => hEagerPres (m + 1) (Function.update f i₀ x) t s
              (fun i => if hi : i = i₀ then by subst hi; simpa using hSampVal x hx
                else by simpa [Function.update, hi] using hfVal i) hs)
            oa s₀ hs₀).bind_left g).symm.evalDist_eq
      rw [heager, evalDist_slotComp_simulateQ_eager_eq_lazy samp (stepSlot m hlt f)
        (fun t s => hSlotComp m hlt f t s hfVal) oa s₀ g]
      exact ((evalDistEq_simulateQ_slot_lazy_eq (fun s slot => Inv s ∧ (used s i₀ = false → slot = none))
        (stepSlot m hlt f) (stepWith m f)
        (fun t s slot hg => hLazyStep m hlt f t s slot hfVal hg.1 hg.2)
        (fun t s slot hg => hLazyPres m hlt f t s slot hfVal hg.1 hg.2)
        oa s₀ none ⟨hs₀, fun _ => rfl⟩).bind_left g).evalDist_eq
    · exact ih (Nat.le_of_succ_le hm)

/-! ## 2. Basic state invariant and staged pre-sampling handlers -/

private def BasicHndlInv (S : Setup) (st : KeyIndState S) : Prop :=
  ∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv ∧
    p.2.pqspkPk.length = kyberPkLen ∧ p.2.pqspkSk.length = 3168

private def StagedStepInv (S : Setup) (st st' : KeyIndState S) : Prop :=
  BasicHndlInv S st' ∧
    (∀ e ∈ st.spkBundles, ∃ e' ∈ st'.spkBundles, e'.1 = e.1) ∧
    (∀ e ∈ st.sessions, ∃ e' ∈ st'.sessions, e'.sid = e.sid)

private theorem pqspkPk_len_of_findHonestBundleIdx {S : Setup} {st : KeyIndState S}
    (hInv : BasicHndlInv S st) {pk : Bytes} {b : Fin S.N_spk_tot}
    (hf : findHonestBundleIdx S st.spkBundles pk = some b) : pk.length = kyberPkLen := by
  unfold findHonestBundleIdx at hf
  cases hfind : st.spkBundles.find? (fun (_, e) => e.pqspkPk == pk) with
  | none => simp [hfind] at hf
  | some p =>
    have hpred := List.find?_some hfind; dsimp only at hpred
    rw [← beq_iff_eq.mp hpred]; exact (hInv p (List.mem_of_find?_eq_some hfind)).2.2.1

private theorem spkBundles_any_flat_iff {S : Setup} {st : KeyIndState S}
    (hInv : BasicHndlInv S st) (u : Fin S.N_id) (j : Fin S.N_recv) :
    st.spkBundles.any (fun ((u', j'), _) => u' * S.N_recv + j' == (spkFlatIdx S u j).val) =
      st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) := by
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨u', j'⟩, b⟩, hmem, hflat⟩
    obtain ⟨hu', hj', _, _⟩ := hInv ((u', j'), b) hmem
    obtain ⟨huEq, hjEq⟩ := spkFlatIdx_inj S ⟨u', hu'⟩ u ⟨j', hj'⟩ j (Fin.ext hflat)
    exact ⟨((u', j'), b), hmem, Prod.ext (congrArg Fin.val huEq) (congrArg Fin.val hjEq)⟩
  · rintro ⟨⟨⟨u', j'⟩, b⟩, hmem, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨((u.val, j.val), b), hmem, rfl⟩

private theorem sessions_any_slot_iff {S : Setup} (st : KeyIndState S)
    {sid : SessionId S} {sSlot : Fin S.N_send_tot} (hs : sendSlotIdx sid = some sSlot) :
    st.sessions.any (fun e => sendSlotIdx e.sid == some sSlot) =
      st.sessions.any (fun e => e.sid == sid) := by
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨e, hm, hsl⟩ => ⟨e, hm, sendSlotIdx_inj hsl hs⟩, fun ⟨e, hm, heq⟩ => ⟨e, hm, heq ▸ hs⟩⟩

private abbrev finishInitiate (S : Setup) (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ss kemCt : Bytes) (st : KeyIndState S) : ProbComp (KeyIndResponse × KeyIndState S) :=
  finishInitiateProb S P sid uEntry bundle ekASk kemCt
    (P.hkdfDerive96 (buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
      (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
      (bundle.opkB?.map fun (_, opkPk) => P.x25519 ekASk opkPk) ss)) st

private def initiateGuard (S : Setup) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) : Option PrincipalEntry :=
  if st.sessions.any (fun e => e.sid == sid) then none
  else match st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => none
  | some (_, uEntry) =>
    if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then none
    else
      let sigPkB := resolveSigPk P st.principals bundle.ikB
      if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
           P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then none
      else some uEntry

private theorem initiateGuard_eq_some_imp_any_false {S : Setup} {P : Primitives}
    {sid : SessionId S} {u : Fin S.N_id} {bundle : PreKeyBundleInput} {st : KeyIndState S}
    {uEntry : PrincipalEntry} (h : initiateGuard S P sid u bundle st = some uEntry) :
    st.sessions.any (fun e => e.sid == sid) = false := by
  unfold initiateGuard at h; cases hA : st.sessions.any (fun e => e.sid == sid) <;> simp [hA] at h ⊢

private def stagedInitiate (S : Setup) (P : Primitives)
    (mEk : ℕ) (ekSks : EkVecFn S) (mCoins : ℕ) (kemCoins : PairVecFn S Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) : StateT (KeyIndState S) ProbComp KeyIndResponse :=
  fun st =>
    match initiateGuard S P sid u bundle st with
    | none => pure (.noneResp, st)
    | some uEntry =>
      (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
        | some b => let idx := pairFlatIdx S b sSlot; if idx.val < mCoins then pure (kemCoins idx) else sampleCoins32
        | none => sampleCoins32) >>= fun coins =>
      match P.kemEncaps bundle.pqspkB coins with
      | none => pure (.noneResp, st)
      | some (ss, kemCt) =>
        (if sSlot.val < mEk then pure (ekSks sSlot) else sampleScalar32) >>= fun ekASk =>
        finishInitiate S P sid uEntry bundle ekASk ss kemCt st

private def finishGenSPK (S : Setup) (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv)
    (uEntry : PrincipalEntry) (spkSk spkPk spkSig : Bytes) (pqPair : Bytes × Bytes)
    (st : KeyIndState S) : ProbComp (KeyIndResponse × KeyIndState S) :=
  sampleRandom64 >>= fun rPq =>
  let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqPair.1) rPq
  let bEntry : SpkBundleEntry := {
    spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
    pqspkSk := pqPair.2, pqspkPk := pqPair.1, pqspkSig := pqspkSig }
  let bundleOut : PreKeyBundleInput := {
    ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
    opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqPair.1, pqspkSig := pqspkSig }
  pure (.bundleResp bundleOut, { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })

private def stagedAcceptCore (S : Setup) (P : Primitives) (kB : Fin S.N_id) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPair? : Option (Bytes × Bytes))
    (hdr : HandshakeHdr) (mkSt1 : List (Nat × UInt32 × UInt32 × Bytes) → KeyIndState S)
    (st : KeyIndState S) : StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
  let accInp : AcceptKeysInput := {
    ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
    opkBSk? := opkPair?.map Prod.fst, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
    trustedPeer := true, replayOk := replayOk, hdr := hdr }
  if !acceptKeysPreChecks P accInp then return .noneResp
  let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
  let drKey := P.hkdfDerive96 (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk)
    (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk)
    (opkPair?.map fun (sk, _) => P.x25519 sk hdr.ekAPk) ss)
  set (mkSt1 usedTriples')
  recordKeyIndResp S P {
    sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk, opkPk? := opkPair?.map Prod.snd,
    pqspkPk := bEntry.pqspkPk, hdr := hdr,
    senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
    drKeyReal := drKey, drKeyRand := drKey }
  match findHonestPrincipal P st.principals hdr.ikAPk with
  | some _ => return .acceptFreshResp | none => return .drKeyResp drKey

private def stagedImpl (S : Setup) (P : Primitives)
    (mKem : ℕ) (kemKeys : KemKeysFn S) (mEk : ℕ) (ekSks : EkVecFn S)
    (mCoins : ℕ) (kemCoins : PairVecFn S Bytes) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q => do
  let st ← get
  match q with
  | .initPrin u => pqxdhKeyIndImpl1KeyReal S P (.initPrin u)
  | .genSPK u j =>
    if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then return .noneResp
    else match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => return .noneResp
    | some (_, uEntry) =>
      liftM (sampleScalar32 >>= fun spkSk => sampleRandom64 >>= fun rSpk =>
        let spkPk := P.x25519Base spkSk
        let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
        (if (spkFlatIdx S u j).val < mKem then pure (kemKeys (spkFlatIdx S u j)) else sampleKemKeyGen P) >>=
          fun pqPair => finishGenSPK S P u j uEntry spkSk spkPk spkSig pqPair st) >>= fun (resp, st') =>
      set st' >>= fun _ => pure resp
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then return .noneResp
    stagedInitiate S P mEk ekSks mCoins kemCoins (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then return .noneResp
    stagedInitiate S P mEk ekSks mCoins kemCoins (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle
  | .acceptOPK kB j o hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then return .noneResp
    if st.usedRecvOPK.contains (kB.val, j.val, o.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val) | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) | return .noneResp
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) | return .noneResp
    if oEntry.consumed then return .noneResp
    stagedAcceptCore S P kB (.recvOPK kB j o) kEntry bEntry (some (oEntry.opkSk, oEntry.opkPk)) hdr
      (fun ut => { st with
        opkEntries := st.opkEntries.map (fun (idx, e) =>
          if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
        usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK, seenKyberBaseKeys := ut }) st
  | .acceptNoOPK kB j l hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) then return .noneResp
    if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val) | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) | return .noneResp
    stagedAcceptCore S P kB (.recvNoOPK kB j l) kEntry bEntry none hdr
      (fun ut => { st with usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
                           seenKyberBaseKeys := ut }) st
  | q => pqxdhKeyIndImpl false S P q

private theorem stagedInitiate_run (S : Setup) (P : Primitives)
    (mEk : ℕ) (ekSks : EkVecFn S) (mCoins : ℕ) (kemCoins : PairVecFn S Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (stagedInitiate S P mEk ekSks mCoins kemCoins sid u sSlot bundle).run st =
      match initiateGuard S P sid u bundle st with
      | none => pure (.noneResp, st)
      | some uEntry =>
        (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
          | some b => let idx := pairFlatIdx S b sSlot; if idx.val < mCoins then pure (kemCoins idx) else sampleCoins32
          | none => sampleCoins32) >>= fun coins =>
        match P.kemEncaps bundle.pqspkB coins with
        | none => pure (.noneResp, st)
        | some (ss, kemCt) =>
          (if sSlot.val < mEk then pure (ekSks sSlot) else sampleScalar32) >>= fun ekASk =>
          finishInitiate S P sid uEntry bundle ekASk ss kemCt st := rfl

private theorem stagedInitiate_state_props {S : Setup} {P : Primitives}
    {mEk mCoins : ℕ} {ekSks kemCoins sid u sSlot bundle} {st : KeyIndState S}
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support ((stagedInitiate S P mEk ekSks mCoins kemCoins sid u sSlot bundle).run st)) :
    p.2.spkBundles = st.spkBundles ∧ (∀ e ∈ st.sessions, ∃ e' ∈ p.2.sessions, e'.sid = e.sid) := by
  rcases p with ⟨resp, st'⟩; rw [stagedInitiate_run] at hp
  cases hG : initiateGuard S P sid u bundle st with
  | none =>
    simp only [hG, mem_support_pure_iff, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
    exact ⟨rfl, fun e he => ⟨e, he, rfl⟩⟩
  | some uEntry =>
    simp only [hG, mem_support_bind_iff] at hp; rcases hp with ⟨coins, _, hp⟩
    cases hEnc : P.kemEncaps bundle.pqspkB coins with
    | none =>
      simp only [hEnc, mem_support_pure_iff, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
      exact ⟨rfl, fun e he => ⟨e, he, rfl⟩⟩
    | some _ =>
      simp only [hEnc, mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hFin⟩
      obtain ⟨hSpk, _, hSess, _⟩ := finishInitiateProb_state_props hFin
      exact ⟨hSpk, fun e he => ⟨e, hSess ▸ List.mem_cons_of_mem _ he, rfl⟩⟩

private theorem stagedImpl_step_invariants {S : Setup} {P : Primitives} (hKem : WellFormedKemδ P)
    (mKem : ℕ) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168)
    (mEk : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (mCoins : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (q : ℕ ⊕ KeyIndQuery S) (st : KeyIndState S) (hInv : BasicHndlInv S st)
    (p : (unifSpec + keyIndSpec S) q × KeyIndState S)
    (hp : p ∈ support (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      stagedImpl S P mKem kemKeys mEk ekSks mCoins kemCoins) q |>.run st)) :
    StagedStepInv S st p.2 := by
  have hRefl : StagedStepInv S st st := ⟨hInv, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
  rcases p with ⟨resp, st'⟩; dsimp only
  rcases q with n | q
  · supp_solve [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      StateT.run_monadLift, monadLift_self, mem_support_bind_iff, mem_support_pure_iff]
  · simp only [QueryImpl.add_apply_inr] at hp
    have hPure : ∀ r : KeyIndResponse, (resp, st') ∈ support (pure (f := ProbComp) (r, st)) →
        StagedStepInv S st st' := fun _ h => by supp_solve [mem_support_pure_iff]
    have hAccCore : ∀ kB sid kE bE opkPair? hdr mkSt1,
        (resp, st') ∈ support ((stagedAcceptCore S P kB sid kE bE opkPair? hdr mkSt1 st).run st) →
        (∀ ut, (mkSt1 ut).spkBundles = st.spkBundles) → (∀ ut, (mkSt1 ut).sessions = st.sessions) →
        StagedStepInv S st st' := fun kB sid kE bE opkPair? hdr mkSt1 h hSpk1 hSess1 => by
      unfold stagedAcceptCore at h; simp only [stateT_run_ite] at h
      split_ifs at h; · exact hPure _ (by simpa [StateT.run_pure] using h)
      cases hdec : P.kemDecaps bE.pqspkSk hdr.kemCt with
      | none => exact hPure _ (by simpa [hdec, StateT.run_pure] using h)
      | some ss =>
        simp only [hdec, StateT.run_bind, StateT.run_set, pure_bind, mem_support_bind_iff] at h
        rcases h with ⟨p1, hp1, hp2⟩
        rcases mem_support_recordKeyIndResp hp1 with ⟨_, hP1⟩
        have hSpk : p1.2.spkBundles = st.spkBundles := by rw [hP1]; exact hSpk1 _
        have hSess : p1.2.sessions = st.sessions := by rw [hP1]; exact hSess1 _
        cases hf : findHonestPrincipal P st.principals hdr.ikAPk <;>
          (simp only [hf, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp2; rcases hp2 with ⟨_, rfl⟩;
           exact ⟨fun e he => hInv e (hSpk ▸ he), fun e he => ⟨e, hSpk.symm ▸ he, rfl⟩,
             fun e he => ⟨e, hSess.symm ▸ he, rfl⟩⟩)
    have hMapSess : ∀ (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S), (∀ e, (f e).sid = e.sid) →
        StagedStepInv S st { st with sessions := st.sessions.map f } := fun f hf =>
      ⟨hInv, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨f e, List.mem_map.mpr ⟨e, he, rfl⟩, hf e⟩⟩
    cases q with
    | initPrin _ | genOPK _ _ _ =>
      simp only [stagedImpl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get,
        pure_bind, stateT_run_ite] at hp
      split_ifs at hp <;> supp_solve [StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff]
    | corruptIK u =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hf : st.principals.find? (fun (idx, _) => idx == u.val) <;>
        supp_solve [hf, StateT.run_set, StateT.run_pure, mem_support_pure_iff]
    | genSPK u j =>
      simp only [stagedImpl, finishGenSPK, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
      · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
        cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => exact hPure _ (by simpa [hpr, StateT.run_pure] using hp)
        | some _ =>
          simp only [hpr, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff] at hp
          rcases hp with ⟨_, _, _, _, ⟨pk, sk⟩, hK, _, _, hp⟩
          have hK' : pk.length = kyberPkLen ∧ sk.length = 3168 := by
            split_ifs at hK
            · simp only [mem_support_pure_iff] at hK; simpa [← hK] using hKemVal (spkFlatIdx S u j)
            · unfold sampleKemKeyGen at hK; simp only [mem_support_bind_iff, mem_support_pure_iff] at hK
              rcases hK with ⟨seed, _, heq⟩; simpa [← heq] using hKem.kemKeyGen_valid seed
          simp only [mem_support_pure_iff, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
          exact ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨u.isLt, j.isLt, hK'⟩) (hInv e),
            fun e he => ⟨e, List.mem_cons_of_mem _ he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
      · exact hPure _ (by simpa [hAny, StateT.run_pure] using hp)
    | initiateOPK u i bundle | initiateNoOPK u i bundle =>
      simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      split_ifs at hp
      · exact hPure _ (by simpa [StateT.run_pure] using hp)
      · obtain ⟨hSpk, hSess⟩ := stagedInitiate_state_props hp
        exact ⟨fun e he => hInv e (hSpk ▸ he), fun e he => ⟨e, hSpk.symm ▸ he, rfl⟩, hSess⟩
    | acceptOPK kB j o hdr =>
      simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      split_ifs at hp <;> try exact hPure _ (by simpa [StateT.run_pure] using hp)
      cases h1 : st.principals.find? (fun (idx, _) => idx == kB.val) with
      | none => exact hPure _ (by simpa [h1, StateT.run_pure] using hp) | some kP =>
      simp only [h1] at hp
      cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact hPure _ (by simpa [h2, StateT.run_pure] using hp) | some bP =>
      simp only [h2] at hp
      cases h3 : st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
      | none => exact hPure _ (by simpa [h3, StateT.run_pure] using hp) | some oP =>
      simp only [h3, stateT_run_ite] at hp
      split_ifs at hp; · exact hPure _ (by simpa [StateT.run_pure] using hp)
      exact hAccCore kB _ kP.2 bP.2 _ hdr _ hp (fun _ => rfl) (fun _ => rfl)
    | acceptNoOPK kB j l hdr =>
      simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      split_ifs at hp <;> try exact hPure _ (by simpa [StateT.run_pure] using hp)
      cases h1 : st.principals.find? (fun (idx, _) => idx == kB.val) with
      | none => exact hPure _ (by simpa [h1, StateT.run_pure] using hp) | some kP =>
      simp only [h1] at hp
      cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => exact hPure _ (by simpa [h2, StateT.run_pure] using hp) | some bP =>
      simp only [h2] at hp
      exact hAccCore kB _ kP.2 bP.2 none hdr _ hp (fun _ => rfl) (fun _ => rfl)
    | testSession sid =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      cases hTest : SignalPqxdh.isKeyIndSessionTestable st sid
      · exact hPure _ (by simpa [hTest, StateT.run_pure] using hp)
      · simp only [hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
        | some _ =>
          simp only [hf1, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
          exact hMapSess _ fun _ => by split_ifs <;> rfl
        | none =>
          simp only [hf1] at hp
          cases hf2 : st.respSessions.find? (fun r => r.sid == sid) <;>
            supp_solve [hf2, StateT.run_set, StateT.run_pure, mem_support_pure_iff]
    | roQuery _ | revealDhSecrets =>
      supp_solve [stagedImpl, pqxdhKeyIndImpl, StateT.run_get, StateT.run_pure, mem_support_pure_iff]
    | revealSessionKey sid =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [hf1, stateT_run_ite] at hp; split_ifs at hp
        · exact hPure _ (by simpa [StateT.run_pure] using hp)
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
          exact hMapSess _ fun _ => by split_ifs <;> rfl
      | none =>
        simp only [hf1] at hp
        cases hf2 : st.respSessions.find? (fun r => r.sid == sid) with
        | none => exact hPure _ (by simpa [hf2, StateT.run_pure] using hp)
        | some _ =>
          simp only [hf2, stateT_run_ite] at hp
          split_ifs at hp <;> supp_solve [StateT.run_set, StateT.run_pure, mem_support_pure_iff]
    | registerKey sk =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hr : SignalPqxdh.registerAdvKey P st.advKeys sk <;>
        supp_solve [hr, StateT.run_set, StateT.run_pure, mem_support_pure_iff]
    | revealSpkSk u j =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hf : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
      | none => exact hPure _ (by simpa [hf, StateT.run_pure] using hp)
      | some _ =>
        simp only [hf, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
        exact ⟨fun _ he => by rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩; split_ifs <;> exact hInv e₀ he₀,
          fun e he => ⟨if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e,
            List.mem_map.mpr ⟨e, he, rfl⟩, by split_ifs <;> rfl⟩, fun e he => ⟨e, he, rfl⟩⟩

/-! ## 3. Step A0: `pqxdhKeyIndImpl1KeyHndl` equals `stagedImpl 0 0 0` on `BasicHndlInv` -/

private theorem evalDistEq_runKeyIndInitiate_eq_staged0 {S : Setup} (P : Primitives)
    (ekSks : Fin S.N_send_tot → Bytes) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (runKeyIndInitiate false S P sid u bundle).run st =ᵈ
      (stagedInitiate S P 0 ekSks 0 kemCoins sid u sSlot bundle).run st := by
  rw [stagedInitiate_run]; unfold runKeyIndInitiate initiateGuard
  simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
  cases st.sessions.any fun e => e.sid == sid
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [StateT.run_pure]; rfl
    | some pr =>
      simp only [stateT_run_ite]
      cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]; rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_pure, bind_assoc, pure_bind]
          exact (evalDistEq_bind_right_of_mem_support sampleScalar32 fun _ _ =>
            evalDistEq_bind_const sampleCoins32 _).trans (evalDistEq_bind_const sampleScalar32 _)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, SignalPqxdh.evalHkdfOrRo,
            Bool.not_false, StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind,
            Nat.not_lt_zero, bind_assoc]
          rw [show (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
              | some _ => sampleCoins32 | none => sampleCoins32) = sampleCoins32 by
            cases findHonestBundleIdx S st.spkBundles bundle.pqspkB <;> rfl]
          refine (evalDistEq_bind_bind_swap sampleScalar32 sampleCoins32 _).trans
            (evalDistEq_bind_right_of_mem_support sampleCoins32 fun coins _ => ?_)
          cases P.kemEncaps bundle.pqspkB coins with
          | none => exact evalDistEq_bind_const sampleScalar32 _
          | some p =>
            apply evalDistEq_of_eq; refine bind_congr fun ekASk => ?_
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind]
            exact (finishInitiateProb_eq_stateT_match P sid pr.2 bundle ekASk p.2 _ st).symm
  · simp only [↓reduceIte, StateT.run_pure]; rfl

private theorem evalDistEq_pqxdhImpl_eq_staged0 {S : Setup} (P : Primitives) (hKem : WellFormedKemδ P)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes) (ekSks : Fin S.N_send_tot → Bytes)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (q : ℕ ⊕ KeyIndQuery S) (st : KeyIndState S) (hInv : BasicHndlInv S st) :
    (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        pqxdhKeyIndImpl1KeyHndl S P) q).run st =ᵈ
      (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins) q).run st := by
  rcases q with n | q; · rfl
  simp only [QueryImpl.add_apply_inr]
  have hAccCore : ∀ kB sid kP (bP : (Nat × Nat) × SpkBundleEntry) opkPair? hdr
      (mkSt1 : List (Nat × UInt32 × UInt32 × Bytes) → KeyIndState S),
      bP ∈ st.spkBundles →
      (∀ ut, { mkSt1 ut with roCache := st.roCache } = mkSt1 ut) →
      ((do
        let (replayOk, usedTriples') :=
          checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
        let accInp : AcceptKeysInput := {
          ikBSk := kP.secIKA0, ikBPk := kP.ikAPk, spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
          opkBSk? := opkPair?.map Prod.fst, pqspkBSk := bP.2.pqspkSk, pqspkBPk := bP.2.pqspkPk,
          trustedPeer := true, replayOk := replayOk, hdr := hdr }
        let some _ := Model.acceptKeys P accInp | return KeyIndResponse.noneResp
        let some ss := P.kemDecaps bP.2.pqspkSk hdr.kemCt | return KeyIndResponse.noneResp
        let secrets := buildSecrets (P.x25519 bP.2.spkSk hdr.ikAPk)
          (P.x25519 kP.secIKA0 hdr.ekAPk) (P.x25519 bP.2.spkSk hdr.ekAPk)
          (opkPair?.map fun (sk, _) => P.x25519 sk hdr.ekAPk) ss
        let (drKey, roCache') ← liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets)
        set { mkSt1 usedTriples' with roCache := roCache' }
        recordKeyIndResp S P {
          sid := sid, respIkPk := kP.ikAPk, spkPk := bP.2.spkPk, opkPk? := opkPair?.map Prod.snd,
          pqspkPk := bP.2.pqspkPk, hdr := hdr,
          senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome,
          drKeyReal := drKey, drKeyRand := drKey }
        match findHonestPrincipal P st.principals hdr.ikAPk with
        | some _ => return KeyIndResponse.acceptFreshResp | none => return KeyIndResponse.drKeyResp drKey :
        StateT (KeyIndState S) ProbComp KeyIndResponse).run st) =ᵈ
      ((stagedAcceptCore S P kB sid kP bP.2 opkPair? hdr mkSt1 st).run st) := by
    intro kB sid kP bP opkPair? hdr mkSt1 hMem hRo
    unfold stagedAcceptCore
    cases hChk : checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk with
    | mk replayOk usedTriples' =>
    dsimp only; simp only [stateT_run_ite]
    let accInp : AcceptKeysInput := {
      ikBSk := kP.secIKA0, ikBPk := kP.ikAPk, spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
      opkBSk? := opkPair?.map Prod.fst, pqspkBSk := bP.2.pqspkSk, pqspkBPk := bP.2.pqspkPk,
      trustedPeer := true, replayOk := replayOk, hdr := hdr }
    have hAcc := acceptKeys_isSome_eq_preChecks P hKem accInp (hInv bP hMem).2.2.2
    cases hMA : Model.acceptKeys P accInp with
    | none =>
      have hPreF : acceptKeysPreChecks P accInp = false := by simpa [hMA] using hAcc.symm
      simp only [accInp] at hMA hPreF; simp only [hPreF, Bool.not_false, ↓reduceIte]; rfl
    | some _ =>
      have hPreT : acceptKeysPreChecks P accInp = true := by simpa [hMA] using hAcc.symm
      simp only [accInp] at hMA hPreT; simp only [hPreT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
      | none => rfl
      | some _ =>
        simp only [SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte, StateT.run_bind,
          StateT.run_monadLift, monadLift_self, pure_bind, hRo]; rfl
  cases q with
  | genSPK u j =>
    simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, finishGenSPK, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    cases st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [StateT.run_pure]; rfl
      | some _ => simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, Nat.not_lt_zero, ↓reduceIte, bind_assoc, pure_bind]; rfl
    · simp only [↓reduceIte, StateT.run_pure]; rfl
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs
    · rfl
    · exact evalDistEq_runKeyIndInitiate_eq_staged0 P ekSks kemCoins _ u _ bundle st
  | acceptOPK kB j o hdr =>
    simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs <;> try rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => rfl | some kP =>
    cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => rfl | some bP =>
    cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => rfl | some oP =>
    simp only [stateT_run_ite]; split_ifs
    · rfl
    · exact hAccCore kB (.recvOPK kB j o) kP.2 bP (some (oP.2.opkSk, oP.2.opkPk)) hdr
        (fun ut => { st with
          opkEntries := st.opkEntries.map (fun (idx, e) =>
            if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
          usedRecvOPK := (kB.val, j.val, o.val) :: st.usedRecvOPK, seenKyberBaseKeys := ut })
        (List.mem_of_find?_eq_some h2) (fun _ => rfl)
  | acceptNoOPK kB j l hdr =>
    simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs <;> try rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => rfl | some kP =>
    cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => rfl | some bP =>
    exact hAccCore kB (.recvNoOPK kB j l) kP.2 bP none hdr
      (fun ut => { st with usedRecvNoOPK := (kB.val, j.val, l.val) :: st.usedRecvNoOPK,
                           seenKyberBaseKeys := ut })
      (List.mem_of_find?_eq_some h2) (fun _ => rfl)
  | _ => rfl

/-! ## 4. Steps A1–A3: Eager pre-sampling of `kemKeys`, `ekSks`, and `kemCoins` -/

private def liftToSlot {S : Setup} {κ α : Type} (c : StateT (KeyIndState S) ProbComp α) :
    StateT (KeyIndState S) (SlotM κ) α := fun st => liftM (c.run st)

private theorem liftToSlot_run {S : Setup} {κ α : Type} (c : StateT (KeyIndState S) ProbComp α)
    (st : KeyIndState S) (slot : Option κ) :
    ((liftToSlot c).run st).run slot = (fun p => (p, slot)) <$> (c.run st) := by
  change (liftM (m := ProbComp) (n := SlotM κ) (c.run st)).run slot = _
  rw [StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp]; rfl

private theorem fst_map_liftToSlot_run {S : Setup} {κ α : Type}
    (c : StateT (KeyIndState S) ProbComp α) (st : KeyIndState S) (slot : Option κ) :
    Prod.fst <$> (((liftToSlot c).run st).run slot) = c.run st := by
  rw [liftToSlot_run, Functor.map_map]; simp

private theorem fst_map_run_liftM {κ α : Type} (mx : ProbComp α) (slot : Option κ) :
    Prod.fst <$> ((liftM (m := ProbComp) (n := SlotM κ) mx).run slot) = mx := by
  rw [StateT.run_monadLift, monadLift_self, map_bind]; simp

private def slotPick {κ : Type} {n : ℕ} (samp : ProbComp κ) (m : ℕ) (f : Fin n → κ)
    (idx : Fin n) : SlotM κ κ :=
  if idx.val < m then pure (f idx) else if idx.val == m then getSlot samp else liftM samp

private theorem slotComp_slotPick {κ : Type} {n : ℕ} (samp : ProbComp κ) (m : ℕ) (f : Fin n → κ)
    (idx : Fin n) : SlotComp samp (slotPick samp m f idx) :=
  SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
    SlotComp.ite _ (fun _ => SlotComp.getSlot _) fun _ => SlotComp.liftComp _ _

private theorem slotPick_eager_bind {κ α : Type} {n : ℕ} (samp : ProbComp κ) (m : ℕ) (hm : m < n)
    (f : Fin n → κ) (x : κ) (idx : Fin n) (k : κ → ProbComp α) :
    ((slotPick samp m f idx >>= fun v => liftM (k v)).run (some x)) =
      (fun a => (a, some x)) <$> ((if idx.val < m + 1 then pure (Function.update f ⟨m, hm⟩ x idx) else samp) >>= k) := by
  have hcmp : (slotPick samp m f idx).run (some x) =
      ((if idx.val < m + 1 then pure (Function.update f ⟨m, hm⟩ x idx) else samp) >>= fun v => pure (v, some x)) := by
    unfold slotPick
    by_cases hlt : idx.val < m
    · have hne : idx ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, Nat.lt_succ_of_lt hlt, Function.update, hne]
    · by_cases heq : idx.val = m
      · have hfin : idx = ⟨m, hm⟩ := Fin.ext heq; simp [hfin, getSlot_run_some]
      · simp [hlt, show ¬ (idx.val < m + 1) by omega, beq_false_of_ne heq, StateT.run_monadLift, monadLift_self]
  rw [StateT.run_bind, hcmp]
  simp only [StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem slotPick_lazy_bind {κ α : Type} {n : ℕ} (samp : ProbComp κ) (m : ℕ)
    (f : Fin n → κ) (idx : Fin n) (slot : Option κ) (hNone : idx.val = m → slot = none)
    (k : κ → ProbComp α) :
    Prod.fst <$> ((slotPick samp m f idx >>= fun v => liftM (k v)).run slot) =
      ((if idx.val < m then pure (f idx) else samp) >>= k) := by
  unfold slotPick
  by_cases hlt : idx.val < m
  · simp only [hlt, ↓reduceIte, pure_bind, fst_map_run_liftM]
  · by_cases heq : idx.val = m
    · have hS := hNone heq; subst hS
      simp only [heq, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, StateT.run_bind, getSlot_run_none,
        map_bind, bind_assoc, pure_bind, fst_map_run_liftM]
    · simp only [hlt, ↓reduceIte, beq_false_of_ne heq, Bool.false_eq_true, StateT.run_bind,
        StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind, map_pure, bind_pure]

private theorem slotPick_support {κ : Type} {n : ℕ} (samp : ProbComp κ) (PVal : κ → Prop)
    (hSamp : ∀ x ∈ support samp, PVal x) (m : ℕ) (f : Fin n → κ) (hf : ∀ i, PVal (f i))
    (idx : Fin n) (slot : Option κ) (hNone : idx.val = m → slot = none)
    {p : κ × Option κ} (hp : p ∈ support ((slotPick samp m f idx).run slot)) :
    PVal p.1 ∧ (idx.val = m ∨ p.2 = slot) := by
  unfold slotPick at hp
  by_cases hlt : idx.val < m
  · simp only [hlt, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; subst hp; exact ⟨hf idx, Or.inr rfl⟩
  · by_cases heq : idx.val = m
    · have hS := hNone heq; subst hS
      simp only [heq, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, getSlot_run_none,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨v, hv, rfl⟩; exact ⟨hSamp v hv, Or.inl heq⟩
    · simp only [hlt, ↓reduceIte, beq_false_of_ne heq, Bool.false_eq_true, StateT.run_monadLift,
        monadLift_self, mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨v, hv, rfl⟩; exact ⟨hSamp v hv, Or.inr rfl⟩

private theorem any_false_imp_of_mono {α β : Type} {l₁ l₂ : List α} {k : α → β} {p : β → Bool}
    (hMono : ∀ e ∈ l₁, ∃ e' ∈ l₂, k e' = k e) (hFalse : l₂.any (fun e => p (k e)) = false) :
    l₁.any (fun e => p (k e)) = false := by
  by_contra hTrue
  rcases List.any_eq_true.mp (Bool.eq_true_of_not_eq_false hTrue) with ⟨e, he, hp⟩
  obtain ⟨e', he', hk⟩ := hMono e he
  exact Bool.false_ne_true (hFalse ▸ List.any_eq_true.mpr ⟨e', he', hk ▸ hp⟩)

private theorem evalDist_stage_kemKeys (S : Setup) (P : Primitives) (hKem : WellFormedKemδ P)
    (ekSks : EkVecFn S) (kemCoins : PairVecFn S Bytes)
    (A : KeyIndAdversary S) (secb : Bool) (g : Bool × KeyIndState S → ProbComp Bool) :
    𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stagedImpl S P S.N_spk_tot kemKeys 0 ekSks 0 kemCoins) A.run).run (KeyIndState.empty S secb) >>= g] =
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins) A.run).run (KeyIndState.empty S secb) >>= g] := by
  let PVal : Bytes × Bytes → Prop := fun x => x.1.length = kyberPkLen ∧ x.2.length = 3168
  have hSampVal : ∀ x ∈ support (sampleKemKeyGen P), PVal x := fun x hx => by
    unfold sampleKemKeyGen at hx; simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
    rcases hx with ⟨seed, _, rfl⟩; exact hKem.kemKeyGen_valid seed
  let used : KeyIndState S → Fin S.N_spk_tot → Bool :=
    fun st b => st.spkBundles.any (fun ((u, j), _) => u * S.N_recv + j == b.val)
  let stepWith : ℕ → KemKeysFn S → QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    fun m f => (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      stagedImpl S P m f 0 ekSks 0 kemCoins
  let slotGenSPK (m : ℕ) (f : KemKeysFn S) (u : Fin S.N_id) (j : Fin S.N_recv)
      (st : KeyIndState S) : SlotM (Bytes × Bytes) (KeyIndResponse × KeyIndState S) :=
    if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then pure (.noneResp, st)
    else match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => pure (.noneResp, st)
    | some (_, uEntry) =>
      (liftM sampleScalar32) >>= fun spkSk => (liftM sampleRandom64) >>= fun rSpk =>
      let spkPk := P.x25519Base spkSk
      let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
      slotPick (sampleKemKeyGen P) m f (spkFlatIdx S u j) >>= fun pqPair =>
      liftM (finishGenSPK S P u j uEntry spkSk spkPk spkSig pqPair st)
  let stepSlot : ℕ → KemKeysFn S →
      QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) (SlotM (Bytes × Bytes))) :=
    fun m f q => match q with
    | .inr (.genSPK u j) => slotGenSPK m f u j
    | q => liftToSlot (stepWith m f q)
  have hSlotGen : ∀ m f u j st, (stepSlot m f (.inr (.genSPK u j))).run st = slotGenSPK m f u j st :=
    fun _ _ _ _ _ => rfl
  refine evalDist_eagerVec_eq_lazy (sampleKemKeyGen P) PVal hSampVal (BasicHndlInv S) used
    stepWith (fun m _ f => stepSlot m f) ?_ ?_ ?_ ?_ ?_
    A.run (KeyIndState.empty S secb) (fun _ h => nomatch h) g S.N_spk_tot le_rfl
  · intro m _ f q st _
    rcases q with n | q; · exact SlotComp.liftComp _ _
    cases q with
    | genSPK u j =>
      rw [hSlotGen]; unfold slotGenSPK
      refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ => ?_
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact SlotComp.pure _ _
      | some _ => exact (SlotComp.liftComp _ _).bind fun _ => (SlotComp.liftComp _ _).bind fun _ =>
          (slotComp_slotPick _ _ _ _).bind fun _ => SlotComp.liftComp _ _
    | _ => exact SlotComp.liftComp _ _
  · intro m hm f x q st _ _ _
    rcases q with n | q; · simp only [stepSlot, liftToSlot_run]; rfl
    have hEq : ∀ q', (∀ u j, q' ≠ KeyIndQuery.genSPK u j) →
        stagedImpl S P m f 0 ekSks 0 kemCoins q' =
          stagedImpl S P (m + 1) (Function.update f ⟨m, hm⟩ x) 0 ekSks 0 kemCoins q' :=
      fun q' hne => by cases q' <;> first | rfl | exact absurd rfl (hne _ _)
    cases q with
    | genSPK u j =>
      rw [hSlotGen]; unfold slotGenSPK
      simp only [stepWith, QueryImpl.add_apply_inr, stagedImpl, StateT.run_bind, StateT.run_get,
        pure_bind, stateT_run_ite]
      cases st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp [StateT.run_pure]
        | some uP =>
          apply evalDistEq_of_eq
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, map_bind, bind_assoc, pure_bind, Prod.mk.eta]
          refine bind_congr fun spkSk => bind_congr fun rSpk => ?_
          have hE := slotPick_eager_bind (sampleKemKeyGen P) m hm f x (spkFlatIdx S u j)
            (fun pqPair => finishGenSPK S P u j uP.2 spkSk (P.x25519Base spkSk)
              (P.sigSign uP.2.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk) pqPair st)
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
            map_eq_bind_pure_comp, Function.comp_def] at hE
          exact hE
      · simp [StateT.run_pure]
    | _ =>
      simp only [stepSlot, liftToSlot_run, stepWith, QueryImpl.add_apply_inr]
      rw [hEq _ fun _ _ h => by cases h]
  · intro m f q st hfVal hInv p hp
    exact (stagedImpl_step_invariants hKem m f hfVal 0 ekSks 0 kemCoins q st hInv p hp).1
  · intro m hm f q st slot _ hInv hSlotNone
    rcases q with n | q; · simp only [stepSlot, fst_map_liftToSlot_run]; rfl
    cases q with
    | genSPK u j =>
      rw [hSlotGen]; unfold slotGenSPK
      simp only [stepWith, QueryImpl.add_apply_inr, stagedImpl, StateT.run_bind, StateT.run_get,
        pure_bind, stateT_run_ite]
      cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp [StateT.run_pure]
        | some uP =>
          apply evalDistEq_of_eq
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, map_bind, bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
          refine bind_congr fun spkSk => bind_congr fun rSpk => ?_
          simpa only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
            map_bind, map_pure, map_eq_bind_pure_comp, Function.comp_def, Prod.mk.eta, bind_pure] using
            slotPick_lazy_bind (sampleKemKeyGen P) m f (spkFlatIdx S u j) slot
              (fun heq => hSlotNone (by
                have hfin : spkFlatIdx S u j = ⟨m, hm⟩ := Fin.ext heq
                unfold used; rw [← hfin, spkBundles_any_flat_iff hInv u j]; exact hAny))
              (fun pqPair => finishGenSPK S P u j uP.2 spkSk (P.x25519Base spkSk)
                (P.sigSign uP.2.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk) pqPair st)
      · simp [StateT.run_pure]
    | _ => simp only [stepSlot, fst_map_liftToSlot_run]; rfl
  · intro m hm f q st slot hfVal hInv hSlotNone y hy
    have hNonGen : ∀ (q0 : ℕ ⊕ KeyIndQuery S) (y0 : _ × Option (Bytes × Bytes)),
        y0 ∈ support (((liftToSlot (stepWith m f q0)).run st).run slot) →
          BasicHndlInv S y0.1.2 ∧ (used y0.1.2 ⟨m, hm⟩ = false → y0.2 = none) := by
      intro q0 y0 hy0
      rw [liftToSlot_run, map_eq_bind_pure_comp, mem_support_bind_iff] at hy0
      rcases hy0 with ⟨p, hp, heq⟩; simp only [Function.comp_def, mem_support_pure_iff] at heq; subst heq
      obtain ⟨hInv', hSpkMono, _⟩ := stagedImpl_step_invariants hKem m f hfVal 0 ekSks 0 kemCoins q0 st hInv p hp
      exact ⟨hInv', fun huNew => hSlotNone (any_false_imp_of_mono (k := Prod.fst)
        (p := fun (u, j) => u * S.N_recv + j == m) hSpkMono huNew)⟩
    rcases q with n | q; · exact hNonGen (.inl n) y hy
    cases q with
    | genSPK u j =>
      rw [hSlotGen] at hy; unfold slotGenSPK at hy
      cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
      · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hy
        cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => supp_solve [hpr, StateT.run_pure, mem_support_pure_iff]
        | some _ =>
          simp only [hpr, finishGenSPK, StateT.run_bind, StateT.run_monadLift, monadLift_self,
            bind_assoc, pure_bind, mem_support_bind_iff] at hy
          rcases hy with ⟨_, _, _, _, ⟨pqPair, slot1⟩, hK, _, _, hy⟩
          simp only [mem_support_pure_iff] at hy; subst hy
          obtain ⟨hLen, hSlot1⟩ := slotPick_support (sampleKemKeyGen P) PVal hSampVal m f hfVal
            (spkFlatIdx S u j) slot (fun heq => hSlotNone (by
              have hfin : spkFlatIdx S u j = ⟨m, hm⟩ := Fin.ext heq
              unfold used; rw [← hfin, spkBundles_any_flat_iff hInv u j]; exact hAny)) hK
          refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨u.isLt, j.isLt, hLen⟩) (hInv e), fun huNew => ?_⟩
          unfold used at huNew; simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huNew
          exact hSlot1.elim (fun heq => absurd heq huNew.1) (fun h => h ▸ hSlotNone huNew.2)
      · supp_solve [hAny, StateT.run_pure, mem_support_pure_iff]
    | _ => exact hNonGen (.inr _) y hy

/-- Parameterized eager-vs-lazy pre-sampling driver for initiator-only slot stages (`ekSks`, `kemCoins`). -/
private theorem evalDist_stage_initSlot {S : Setup} {n : ℕ}
    (samp : ProbComp Bytes) (hSampVal : ∀ x ∈ support samp, x.length = 32)
    (slotOf : Fin n → Fin S.N_send_tot)
    (stepStaged : ℕ → (Fin n → Bytes) → QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (stepInit : ℕ → (Fin n → Bytes) → SessionId S → Fin S.N_id → Fin S.N_send_tot → PreKeyBundleInput →
      StateT (KeyIndState S) ProbComp KeyIndResponse)
    (slotInit : ℕ → (Fin n → Bytes) → SessionId S → Fin S.N_id → Fin S.N_send_tot → PreKeyBundleInput →
      KeyIndState S → SlotM Bytes (KeyIndResponse × KeyIndState S))
    (hInvStaged : ∀ m f q st, BasicHndlInv S st →
      ∀ p ∈ support (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        stepStaged m f) q |>.run st),
      BasicHndlInv S p.2 ∧ (∀ e ∈ st.sessions, ∃ e' ∈ p.2.sessions, e'.sid = e.sid))
    (hNonInitEq : ∀ m (hm : m < n) f x q,
      (∀ u i b, q ≠ .initiateOPK u i b) → (∀ u i b, q ≠ .initiateNoOPK u i b) →
      stepStaged m f q = stepStaged (m + 1) (Function.update f ⟨m, hm⟩ x) q)
    (hInitOpk : ∀ m f u i b st, (stepStaged m f (.initiateOPK u i b)).run st =
      if b.opkB?.isNone then pure (.noneResp, st)
      else (stepInit m f (.sendOPK u i) u (sendOpkFlatIdx S u i) b).run st)
    (hInitNoOpk : ∀ m f u i b st, (stepStaged m f (.initiateNoOPK u i b)).run st =
      if b.opkB?.isSome then pure (.noneResp, st)
      else (stepInit m f (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) b).run st)
    (hSlotComp : ∀ m f sid u sSlot b st, SlotComp samp (slotInit m f sid u sSlot b st))
    (hEager : ∀ m (hm : m < n) f x sid u sSlot b st,
      (slotInit m f sid u sSlot b st).run (some x) =ᵈ
        (fun p => (p, some x)) <$> ((stepInit (m + 1) (Function.update f ⟨m, hm⟩ x) sid u sSlot b).run st))
    (hLazy : ∀ m (hm : m < n) f, (∀ i, (f i).length = 32) → ∀ sid u sSlot b st slot,
      sendSlotIdx sid = some sSlot → BasicHndlInv S st →
      (st.sessions.any (fun e => sendSlotIdx e.sid == some (slotOf ⟨m, hm⟩)) = false → slot = none) →
      Prod.fst <$> ((slotInit m f sid u sSlot b st).run slot) =ᵈ (stepInit m f sid u sSlot b).run st ∧
      ∀ y ∈ support ((slotInit m f sid u sSlot b st).run slot),
        y.1.2.spkBundles = st.spkBundles ∧
        (y.1.2.sessions.any (fun e => sendSlotIdx e.sid == some (slotOf ⟨m, hm⟩)) = false → y.2 = none))
    (A : KeyIndAdversary S) (secb : Bool) (g : Bool × KeyIndState S → ProbComp Bool) :
    𝒟[sampleFinVec n samp >>= fun f =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stepStaged n f) A.run).run (KeyIndState.empty S secb) >>= g] =
      𝒟[sampleFinVec n samp >>= fun f =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stepStaged 0 f) A.run).run (KeyIndState.empty S secb) >>= g] := by
  let used : KeyIndState S → Fin n → Bool := fun st i => st.sessions.any (fun e => sendSlotIdx e.sid == some (slotOf i))
  let stepWith : ℕ → (Fin n → Bytes) → QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    fun m f => (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + stepStaged m f
  let stepSlot : ℕ → (Fin n → Bytes) → QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) (SlotM Bytes)) :=
    fun m f q => match q with
    | .inr (.initiateOPK u i b) =>
      if b.opkB?.isNone then pure .noneResp else fun st => slotInit m f (.sendOPK u i) u (sendOpkFlatIdx S u i) b st
    | .inr (.initiateNoOPK u i b) =>
      if b.opkB?.isSome then pure .noneResp else fun st => slotInit m f (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) b st
    | q => liftToSlot (stepWith m f q)
  refine evalDist_eagerVec_eq_lazy samp (fun x => x.length = 32) hSampVal (BasicHndlInv S) used
    stepWith (fun m _ f => stepSlot m f) ?_ ?_ ?_ ?_ ?_
    A.run (KeyIndState.empty S secb) (fun _ h => nomatch h) g n le_rfl
  · intro m _ f q st _
    rcases q with k | q; · exact SlotComp.liftComp _ _
    cases q with
    | initiateOPK u i b | initiateNoOPK u i b =>
      dsimp only [stepSlot]; rw [stateT_run_ite]
      exact SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ => hSlotComp m f _ u _ b st
    | _ => exact SlotComp.liftComp _ _
  · intro m hm f x q st _ _ _
    rcases q with k | q; · simp only [stepSlot, liftToSlot_run]; rfl
    cases q with
    | initiateOPK u i b =>
      simp only [stepSlot, stepWith, QueryImpl.add_apply_inr, hInitOpk, stateT_run_ite]; split_ifs
      · simp [StateT.run_pure]
      · exact hEager m hm f x _ u _ b st
    | initiateNoOPK u i b =>
      simp only [stepSlot, stepWith, QueryImpl.add_apply_inr, hInitNoOpk, stateT_run_ite]; split_ifs
      · simp [StateT.run_pure]
      · exact hEager m hm f x _ u _ b st
    | _ =>
      simp only [stepSlot, liftToSlot_run, stepWith, QueryImpl.add_apply_inr]
      rw [hNonInitEq m hm f x _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)]
  · intro m f q st _ hInv p hp; exact (hInvStaged m f q st hInv p hp).1
  · intro m hm f q st slot hfVal hInv hSlotNone
    rcases q with k | q; · simp only [stepSlot, fst_map_liftToSlot_run]; rfl
    cases q with
    | initiateOPK u i b =>
      simp only [stepSlot, stepWith, QueryImpl.add_apply_inr, hInitOpk, stateT_run_ite]; split_ifs
      · simp [StateT.run_pure]
      · exact (hLazy m hm f hfVal _ u _ b st slot rfl hInv hSlotNone).1
    | initiateNoOPK u i b =>
      simp only [stepSlot, stepWith, QueryImpl.add_apply_inr, hInitNoOpk, stateT_run_ite]; split_ifs
      · simp [StateT.run_pure]
      · exact (hLazy m hm f hfVal _ u _ b st slot rfl hInv hSlotNone).1
    | _ => simp only [stepSlot, fst_map_liftToSlot_run]; rfl
  · intro m hm f q st slot hfVal hInv hSlotNone y hy
    have hNonInit : ∀ (q0 : ℕ ⊕ KeyIndQuery S) (y0 : _ × Option Bytes),
        y0 ∈ support (((liftToSlot (stepWith m f q0)).run st).run slot) →
          BasicHndlInv S y0.1.2 ∧ (used y0.1.2 ⟨m, hm⟩ = false → y0.2 = none) := by
      intro q0 y0 hy0
      rw [liftToSlot_run, map_eq_bind_pure_comp, mem_support_bind_iff] at hy0
      rcases hy0 with ⟨p, hp, heq⟩; simp only [Function.comp_def, mem_support_pure_iff] at heq; subst heq
      obtain ⟨hInv', hSessMono⟩ := hInvStaged m f q0 st hInv p hp
      exact ⟨hInv', fun huNew => hSlotNone (any_false_imp_of_mono (k := KeyIndInitiatorEntry.sid)
        (p := fun sid => sendSlotIdx sid == some (slotOf ⟨m, hm⟩)) hSessMono huNew)⟩
    rcases q with k | q; · exact hNonInit (.inl k) y hy
    cases q with
    | initiateOPK u i b | initiateNoOPK u i b =>
      simp only [stepSlot, stateT_run_ite] at hy; split_ifs at hy
      · supp_solve [StateT.run_pure, mem_support_pure_iff]
      · obtain ⟨hSpk, hMon⟩ := (hLazy m hm f hfVal _ u _ b st slot rfl hInv hSlotNone).2 y hy
        exact ⟨fun e he => hInv e (hSpk ▸ he), hMon⟩
    | _ => exact hNonInit (.inr _) y hy

private theorem evalDist_stage_ekSks (S : Setup) (P : Primitives) (hKem : WellFormedKemδ P)
    (kemKeys : KemKeysFn S)
    (hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168)
    (kemCoins : PairVecFn S Bytes)
    (A : KeyIndAdversary S) (secb : Bool) (g : Bool × KeyIndState S → ProbComp Bool) :
    𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks 0 kemCoins) A.run).run (KeyIndState.empty S secb) >>= g] =
      𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stagedImpl S P S.N_spk_tot kemKeys 0 ekSks 0 kemCoins) A.run).run (KeyIndState.empty S secb) >>= g] := by
  let slotInit (m : ℕ) (ekSks : EkVecFn S) (sid : SessionId S) (u : Fin S.N_id)
      (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
      SlotM Bytes (KeyIndResponse × KeyIndState S) :=
    match initiateGuard S P sid u bundle st with
    | none => pure (.noneResp, st)
    | some uEntry =>
      (liftM sampleCoins32) >>= fun coins =>
      match P.kemEncaps bundle.pqspkB coins with
      | none => pure (.noneResp, st)
      | some (ss, kemCt) =>
        slotPick sampleScalar32 m ekSks sSlot >>= fun ekASk =>
        liftM (finishInitiate S P sid uEntry bundle ekASk ss kemCt st)
  refine evalDist_stage_initSlot sampleScalar32 (fun _ hx => length_of_mem_support_sampleScalar32 hx) (fun s => s)
    (fun m f => stagedImpl S P S.N_spk_tot kemKeys m f 0 kemCoins)
    (fun m f => stagedInitiate S P m f 0 kemCoins) slotInit
    (fun m f q st hInv p hp => let h := stagedImpl_step_invariants hKem S.N_spk_tot kemKeys hKemVal m f 0 kemCoins q st hInv p hp; ⟨h.1, h.2.2⟩)
    (fun m hm f x q h1 h2 => by cases q <;> first | rfl | exact absurd rfl (h1 _ _ _) | exact absurd rfl (h2 _ _ _))
    (fun _ _ _ _ _ _ => by simp [stagedImpl, stateT_run_ite])
    (fun _ _ _ _ _ _ => by simp [stagedImpl, stateT_run_ite])
    ?_ ?_ ?_ A secb g
  · intro m f sid u sSlot bundle st; dsimp only [slotInit]
    cases initiateGuard S P sid u bundle st with
    | none => exact SlotComp.pure _ _
    | some _ => refine (SlotComp.liftComp _ _).bind fun coins => ?_
                cases P.kemEncaps bundle.pqspkB coins with
                | none => exact SlotComp.pure _ _
                | some _ => exact (slotComp_slotPick _ _ _ _).bind fun _ => SlotComp.liftComp _ _
  · intro m hm f x sid u sSlot bundle st; dsimp only [slotInit]; rw [stagedInitiate_run]
    cases initiateGuard S P sid u bundle st with
    | none => simp
    | some _ =>
      simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [show (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with | some _ => sampleCoins32 | none => sampleCoins32) =
          sampleCoins32 by cases findHonestBundleIdx S st.spkBundles bundle.pqspkB <;> rfl]
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
      apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
      cases P.kemEncaps bundle.pqspkB coins with
      | none => simp | some _ => exact slotPick_eager_bind sampleScalar32 m hm f x sSlot _
  · intro m hm f _ sid u sSlot bundle st slot hSid _ hSlotNone; dsimp only [slotInit]; rw [stagedInitiate_run]
    cases hG : initiateGuard S P sid u bundle st with
    | none => refine ⟨by simp, fun y hy => by supp_solve [StateT.run_pure, mem_support_pure_iff]⟩
    | some _ =>
      have hNoneIf : sSlot.val = m → slot = none := fun heq =>
        hSlotNone (by rw [show (⟨m, hm⟩ : Fin S.N_send_tot) = sSlot from (Fin.ext heq).symm,
          sessions_any_slot_iff st hSid]; exact initiateGuard_eq_some_imp_any_false hG)
      simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [show (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with | some _ => sampleCoins32 | none => sampleCoins32) =
          sampleCoins32 by cases findHonestBundleIdx S st.spkBundles bundle.pqspkB <;> rfl]
      constructor
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
        apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
        cases P.kemEncaps bundle.pqspkB coins with
        | none => simp | some _ => exact slotPick_lazy_bind sampleScalar32 m f sSlot slot hNoneIf _
      · intro y hy
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hy
        rcases hy with ⟨coins, _, hy⟩
        cases hEnc : P.kemEncaps bundle.pqspkB coins with
        | none => supp_solve [hEnc, StateT.run_pure, mem_support_pure_iff]
        | some _ =>
          simp only [hEnc, StateT.run_bind, mem_support_bind_iff] at hy
          rcases hy with ⟨⟨ekASk, slot1⟩, hEk, hFin⟩
          simp only [StateT.run_monadLift, monadLift_self, mem_support_bind_iff, mem_support_pure_iff] at hFin
          rcases hFin with ⟨p, hpFin, rfl⟩
          obtain ⟨hSpk, _, hSess, hSidEq⟩ := finishInitiateProb_state_props hpFin
          have hSlot1 := (slotPick_support sampleScalar32 (fun _ => True) (fun _ _ => trivial) m f
            (fun _ => trivial) sSlot slot hNoneIf hEk).2
          refine ⟨hSpk, fun huNew => ?_⟩
          rw [hSess, List.any_cons, Bool.or_eq_false_iff, hSidEq, hSid] at huNew
          rcases hSlot1 with heq | rfl
          · exact absurd (Fin.ext heq : sSlot = ⟨m, hm⟩) (by simpa using huNew.1)
          · exact hSlotNone huNew.2

private theorem evalDist_stage_kemCoins (S : Setup) (P : Primitives) (hKem : WellFormedKemδ P)
    (kemKeys : KemKeysFn S)
    (hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168)
    (ekSks : EkVecFn S) (A : KeyIndAdversary S) (secb : Bool) (g : Bool × KeyIndState S → ProbComp Bool) :
    𝒟[sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks (S.N_spk_tot * S.N_send_tot) kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] =
      𝒟[sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks 0 kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] := by
  let slotInit (m : ℕ) (kemCoins : PairVecFn S Bytes) (sid : SessionId S)
      (u : Fin S.N_id) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
      SlotM Bytes (KeyIndResponse × KeyIndState S) :=
    match initiateGuard S P sid u bundle st with
    | none => pure (.noneResp, st)
    | some uEntry =>
      (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
        | some b => slotPick sampleCoins32 m kemCoins (pairFlatIdx S b sSlot)
        | none => liftM sampleCoins32) >>= fun coins =>
      liftM (match P.kemEncaps bundle.pqspkB coins with
        | none => pure (KeyIndResponse.noneResp, st)
        | some (ss, kemCt) => finishInitiate S P sid uEntry bundle (ekSks sSlot) ss kemCt st)
  refine evalDist_stage_initSlot sampleCoins32 (fun _ hx => length_of_mem_support_sampleCoins32 hx)
    (fun idx => (pairUnflat S idx).2)
    (fun m f => stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks m f)
    (fun m f => stagedInitiate S P S.N_send_tot ekSks m f) slotInit
    (fun m f q st hInv p hp => let h := stagedImpl_step_invariants hKem S.N_spk_tot kemKeys hKemVal S.N_send_tot ekSks m f q st hInv p hp; ⟨h.1, h.2.2⟩)
    (fun m hm f x q h1 h2 => by cases q <;> first | rfl | exact absurd rfl (h1 _ _ _) | exact absurd rfl (h2 _ _ _))
    (fun _ _ _ _ _ _ => by simp [stagedImpl, stateT_run_ite])
    (fun _ _ _ _ _ _ => by simp [stagedImpl, stateT_run_ite])
    ?_ ?_ ?_ A secb g
  · intro m f sid u sSlot bundle st; dsimp only [slotInit]
    cases initiateGuard S P sid u bundle st with
    | none => exact SlotComp.pure _ _
    | some _ =>
      refine SlotComp.bind ?_ fun _ => SlotComp.liftComp _ _
      cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
      | none => exact SlotComp.liftComp _ _ | some _ => exact slotComp_slotPick _ _ _ _
  · intro m hm f x sid u sSlot bundle st; dsimp only [slotInit]; rw [stagedInitiate_run]
    cases initiateGuard S P sid u bundle st with
    | none => simp
    | some _ =>
      simp only [sSlot.isLt, ↓reduceIte, pure_bind]
      cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
      | none => simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp,
          bind_assoc, pure_bind, Function.comp_def]; rfl
      | some b => exact evalDistEq_of_eq (slotPick_eager_bind sampleCoins32 m hm f x (pairFlatIdx S b sSlot) _)
  · intro m hm f hfVal sid u sSlot bundle st slot hSid hInv hSlotNone; dsimp only [slotInit]; rw [stagedInitiate_run]
    cases hG : initiateGuard S P sid u bundle st with
    | none => refine ⟨by simp, fun y hy => by supp_solve [StateT.run_pure, mem_support_pure_iff]⟩
    | some _ =>
      simp only [sSlot.isLt, ↓reduceIte, pure_bind]
      cases hfb : findHonestBundleIdx S st.spkBundles bundle.pqspkB with
      | none =>
        constructor
        · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc,
            pure_bind, map_pure, bind_pure]; rfl
        · intro y hy
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hy
          rcases hy with ⟨coins, _, hy⟩
          cases hEnc : P.kemEncaps bundle.pqspkB coins with
          | none => supp_solve [hEnc, mem_support_pure_iff]
          | some _ =>
            simp only [hEnc, mem_support_pure_iff] at hy; rcases hy with ⟨p, hpFin, rfl⟩
            obtain ⟨hSpk, _, hSess, _⟩ := finishInitiateProb_state_props hpFin
            exact ⟨hSpk, fun huNew => hSlotNone (by rw [hSess, List.any_cons, Bool.or_eq_false_iff] at huNew; exact huNew.2)⟩
      | some b =>
        have hPkLen := pqspkPk_len_of_findHonestBundleIdx hInv hfb
        have hNoneIf : (pairFlatIdx S b sSlot).val = m → slot = none := fun heq => by
          have hsEq : (pairUnflat S ⟨m, hm⟩).2 = sSlot := by rw [← (Fin.ext heq : pairFlatIdx S b sSlot = ⟨m, hm⟩), pairUnflat_pairFlatIdx]
          exact hSlotNone (by rw [hsEq, sessions_any_slot_iff st hSid]; exact initiateGuard_eq_some_imp_any_false hG)
        constructor
        · exact evalDistEq_of_eq (slotPick_lazy_bind sampleCoins32 m f (pairFlatIdx S b sSlot) slot hNoneIf _)
        · intro y hy
          simp only [StateT.run_bind, mem_support_bind_iff] at hy
          rcases hy with ⟨⟨coins, slot1⟩, hC, hy⟩
          obtain ⟨hcLen, hOr⟩ := slotPick_support sampleCoins32 (fun c => c.length = 32)
            (fun _ hc => length_of_mem_support_sampleCoins32 hc) m f hfVal (pairFlatIdx S b sSlot) slot hNoneIf hC
          simp only [StateT.run_monadLift, monadLift_self, mem_support_bind_iff, mem_support_pure_iff] at hy
          rcases hy with ⟨p, hp, rfl⟩
          cases hEnc : P.kemEncaps bundle.pqspkB coins with
          | none =>
            have hSome := hKem.kemEncaps_isSome bundle.pqspkB coins (by simpa [kyberPkLen] using hPkLen) hcLen
            simp [hEnc] at hSome
          | some _ =>
            simp only [hEnc] at hp
            obtain ⟨hSpk, _, hSess, hSidEq⟩ := finishInitiateProb_state_props hp
            refine ⟨hSpk, fun huNew => ?_⟩
            rw [hSess, List.any_cons, Bool.or_eq_false_iff, hSidEq, hSid] at huNew
            rcases hOr with heq | rfl
            · have hsEq : (pairUnflat S ⟨m, hm⟩).2 = sSlot := by
                rw [← (Fin.ext heq : pairFlatIdx S b sSlot = ⟨m, hm⟩), pairUnflat_pairFlatIdx]
              rw [hsEq] at huNew; simp at huNew
            · exact hSlotNone huNew.2

/-! ## 5. Step A4: Full eager-table equivalence `pqxdhKeyInd1KeyHndlExp =ᵈ hndlKemHybridExpCore 0` -/

private theorem stagedFull_eq_hndlKemHybridImpl0 (S : Setup) (P : Primitives) (tbl : HndlTables S) :
    stagedImpl S P S.N_spk_tot tbl.kemKeys S.N_send_tot tbl.ekSks
      (S.N_spk_tot * S.N_send_tot) tbl.kemCoins = hndlKemHybridImpl S P 0 tbl := by
  have hInit : ∀ sid u sSlot bundle st,
      (stagedInitiate S P S.N_send_tot tbl.ekSks (S.N_spk_tot * S.N_send_tot) tbl.kemCoins
        sid u sSlot bundle).run st = (hndlKemHybridInitiate S P 0 tbl sid u sSlot bundle).run st := by
    intro sid u sSlot bundle st
    rw [stagedInitiate_run]; unfold initiateGuard hndlKemHybridInitiate
    simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
    cases st.sessions.any (fun e => e.sid == sid)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [StateT.run_pure]
      | some pr =>
        simp only [stateT_run_ite]
        cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle; · simp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig); · simp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sSlot.isLt, Nat.not_lt_zero, pure_bind]
        cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
        | none =>
          dsimp only; simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
          refine bind_congr fun coins => ?_
          cases P.kemEncaps bundle.pqspkB coins with
          | none => simp only [StateT.run_pure]
          | some p => exact finishInitiateProb_eq_stateT_match P sid pr.2 bundle (tbl.ekSks sSlot) p.2 _ st
        | some b =>
          dsimp only; simp only [(pairFlatIdx S b sSlot).isLt, ↓reduceIte, pure_bind]
          cases P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S b sSlot)) with
          | none => simp only [StateT.run_pure]
          | some p => exact finishInitiateProb_eq_stateT_match P sid pr.2 bundle (tbl.ekSks sSlot) p.2 _ st
    · simp only [↓reduceIte, StateT.run_pure]
  funext q
  cases q with
  | genSPK u j =>
    ext st; change (stagedImpl _ _ _ _ _ _ _ _ _).run st = (hndlKemHybridImpl _ _ _ _ _).run st
    simp only [stagedImpl, finishGenSPK, hndlKemHybridImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
    cases st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [StateT.run_pure]
      | some _ => simp only [(spkFlatIdx S u j).isLt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    · simp only [↓reduceIte, StateT.run_pure]
  | initiateOPK u i bundle | initiateNoOPK u i bundle =>
    ext st; change (stagedImpl _ _ _ _ _ _ _ _ _).run st = (hndlKemHybridImpl _ _ _ _ _).run st
    simp only [stagedImpl, hndlKemHybridImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs
    · rfl
    · exact hInit _ u _ bundle st
  | acceptOPK kB j o hdr =>
    ext st; change (stagedImpl _ _ _ _ _ _ _ _ _).run st = (hndlKemHybridImpl _ _ _ _ _).run st
    simp only [stagedImpl, stagedAcceptCore, hndlKemHybridImpl, findHonestCtSlotBelow_zero, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs <;> try rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => rfl | some _ =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => rfl | some bP =>
    cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with | none => rfl | some oP =>
    simp only [stateT_run_ite, Option.map_some]; split_ifs <;> try rfl
    cases P.kemDecaps bP.2.pqspkSk hdr.kemCt <;>
      (simp only [StateT.run_bind]; try rfl)
  | acceptNoOPK kB j l hdr =>
    ext st; change (stagedImpl _ _ _ _ _ _ _ _ _).run st = (hndlKemHybridImpl _ _ _ _ _).run st
    simp only [stagedImpl, stagedAcceptCore, hndlKemHybridImpl, findHonestCtSlotBelow_zero, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs <;> try rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with | none => rfl | some _ =>
    cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with | none => rfl | some bP =>
    simp only [stateT_run_ite, Option.map_none]; split_ifs <;> try rfl
    cases P.kemDecaps bP.2.pqspkSk hdr.kemCt <;>
      (simp only [StateT.run_bind]; try rfl)
  | _ => rfl

private theorem evalDist_pqxdhKeyInd1KeyHndlExp_eq_core (S : Setup) (P : Primitives)
    (hKem : WellFormedKemδ P) (A : KeyIndAdversary S) :
    𝒟[pqxdhKeyInd1KeyHndlExp S P A] = 𝒟[hndlKemHybridExpCore S P 0 A] := by
  let finish : Bool → Bool × KeyIndState S → ProbComp Bool :=
    fun secb p => if !allTestedCleanHndl P p.2 then $ᵗ Bool else pure (p.1 == secb)
  let baseLift := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp)
  rw [show 𝒟[hndlKemHybridExpCore S P 0 A] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun secb => sampleHndlTables S P >>= fun tbl =>
        (simulateQ (baseLift + hndlKemHybridImpl S P 0 tbl) A.run).run (KeyIndState.empty S secb) >>=
          finish secb] from OracleComp.evalDist_bind_bind_swap (sampleHndlTables S P) ($ᵗ Bool) _]
  unfold pqxdhKeyInd1KeyHndlExp
  refine evalDist_bind_congr_of_mem_support ($ᵗ Bool) _ _ fun secb _ => ?_
  unfold sampleHndlTables; simp only [bind_assoc, pure_bind]
  have hKemVal_of : ∀ kemKeys ∈ support (sampleFinVec S.N_spk_tot (sampleKemKeyGen P)),
      ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168 :=
    fun kemKeys hK => sampleFinVec_support (P := fun x : Bytes × Bytes => x.1.length = kyberPkLen ∧ x.2.length = 3168)
      (fun x hx => by unfold sampleKemKeyGen at hx; simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
                      rcases hx with ⟨seed, _, rfl⟩; exact hKem.kemKeyGen_valid seed) kemKeys hK
  let runStaged (mK mE mC : ℕ) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
      (ekSks : Fin S.N_send_tot → Bytes) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) :=
    (simulateQ (baseLift + stagedImpl S P mK kemKeys mE ekSks mC kemCoins) A.run).run
      (KeyIndState.empty S secb) >>= finish secb
  let wrap (F : (Fin S.N_spk_tot → Bytes × Bytes) → (Fin S.N_send_tot → Bytes) →
      (Fin (S.N_spk_tot * S.N_send_tot) → Bytes) → ProbComp Bool) :=
    sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
    sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
    sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins => F kemKeys ekSks kemCoins
  symm
  calc 𝒟[wrap fun kemKeys ekSks kemCoins =>
          sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
            (simulateQ (baseLift + hndlKemHybridImpl S P 0 { kemKeys, ekSks, kemCoins, randSs })
              A.run).run (KeyIndState.empty S secb) >>= finish secb]
      = 𝒟[wrap (runStaged S.N_spk_tot S.N_send_tot (S.N_spk_tot * S.N_send_tot))] :=
        evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys _ =>
          evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ =>
          evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ => by
            simp_rw [← stagedFull_eq_hndlKemHybridImpl0 S P { kemKeys, ekSks, kemCoins, randSs := _ }]
            exact OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32) _
    _ = 𝒟[wrap (runStaged S.N_spk_tot S.N_send_tot 0)] :=
        evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys hK =>
          evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ =>
            evalDist_stage_kemCoins S P hKem kemKeys (hKemVal_of kemKeys hK) ekSks A secb (finish secb)
    _ = 𝒟[wrap (runStaged S.N_spk_tot 0 0)] :=
        evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys hK => by
          rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_send_tot sampleScalar32),
              OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_send_tot sampleScalar32)]
          exact evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ =>
            evalDist_stage_ekSks S P hKem kemKeys (hKemVal_of kemKeys hK) kemCoins A secb (finish secb)
    _ = 𝒟[wrap (runStaged 0 0 0)] := by
        dsimp only [wrap]
        rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P)),
            OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))]
        refine evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ => ?_
        rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P)),
            OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))]
        exact evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ =>
          evalDist_stage_kemKeys S P hKem ekSks kemCoins A secb (finish secb)
    _ = 𝒟[wrap fun _ _ _ =>
            (simulateQ (baseLift + pqxdhKeyIndImpl1KeyHndl S P) A.run).run (KeyIndState.empty S secb) >>=
              finish secb] :=
        evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys hK =>
          evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ =>
          evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ =>
            ((evalDistEq_simulateQ_stateT_congr_of_inv (BasicHndlInv S)
              (baseLift + stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins)
              (baseLift + pqxdhKeyIndImpl1KeyHndl S P)
              (fun q st hInv => (evalDistEq_pqxdhImpl_eq_staged0 P hKem kemKeys ekSks kemCoins q st hInv).symm)
              (fun q st hInv p hp =>
                (stagedImpl_step_invariants hKem 0 kemKeys (hKemVal_of kemKeys hK) 0 ekSks 0 kemCoins q st hInv p hp).1)
              A.run (KeyIndState.empty S secb) (fun _ h => nomatch h)).bind_left (finish secb)).evalDist_eq
    _ = 𝒟[(simulateQ (baseLift + pqxdhKeyIndImpl1KeyHndl S P) A.run).run (KeyIndState.empty S secb) >>=
        finish secb] := by
        dsimp only [wrap]
        rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_spk_tot (sampleKemKeyGen P)),
            OracleComp.evalDist_bind_const (sampleFinVec S.N_send_tot sampleScalar32),
            OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]

/-! ## 6. Static collision probability bounds and Hop 0 → Hop 1 headline -/

private theorem div_two_mul_inv_pow_eq (n k : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ k) =
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) := by
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by nat_ring⟩
    · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; nat_ring⟩
  have hcast : ((n * (n - 1) : ℕ) : ℝ≥0∞) = 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (Nat.mul_div_cancel' heven).symm
  rw [hcast, pow_succ, mul_comm ((2 : ℝ≥0∞) ^ k) 2, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  simp [div_eq_mul_inv]

private theorem evalDist_sampleHndlTables_kem_coins {S : Setup} (P : Primitives)
    (g : (Fin S.N_spk_tot → Bytes × Bytes) → (Fin (S.N_spk_tot * S.N_send_tot) → Bytes) → ProbComp Bool) :
    𝒟[sampleHndlTables S P >>= fun tbl => g tbl.kemKeys tbl.kemCoins] =
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins => g kemKeys kemCoins] := by
  unfold sampleHndlTables; simp only [bind_assoc, pure_bind]
  refine evalDist_bind_congr_of_mem_support _ _ _ fun _ _ => ?_
  rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_send_tot sampleScalar32)]
  exact evalDist_bind_congr_of_mem_support _ _ _ fun _ _ =>
    OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32) _

private theorem evalDist_sampleFinVec_pair_beq {α β : Type} [BEq β] [LawfulBEq β] {n : ℕ}
    (samp : ProbComp α) (proj : α → β) {i j : Fin n} (hlt : i < j) :
    𝒟[sampleFinVec n samp >>= fun f => pure (proj (f i) == proj (f j))] =
      𝒟[samp >>= fun x => samp >>= fun y => pure (proj y == proj x)] := by
  have hSymm : (sampleFinVec n samp >>= fun f => pure (proj (f i) == proj (f j))) =
      (((fun f : Fin n → α => (f i, f j)) <$> sampleFinVec n samp) >>= fun p => pure (proj p.2 == proj p.1)) := by
    rw [bind_map_left]
    exact bind_congr fun f => congrArg pure (by by_cases h : proj (f i) = proj (f j) <;> simp [h, eq_comm])
  rw [hSymm, ((evalDist_sampleFinVec_pair samp hlt).bind_left fun p : α × α => pure (proj p.2 == proj p.1)).evalDist_eq]
  simp only [bind_assoc, pure_bind]

private theorem pr_hasPkCollision_le (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) :
    𝒟[sampleHndlTables S P >>= fun tbl => pure (hasPkCollision tbl)] {true} ≤
      ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by
  rw [show (sampleHndlTables S P >>= fun tbl => pure (hasPkCollision tbl)) =
      (sampleHndlTables S P >>= fun tbl => pure (decide (∃ b₁ b₂ : Fin S.N_spk_tot, b₁ < b₂ ∧
        ((tbl.kemKeys b₁).1 == (tbl.kemKeys b₂).1) = true))) from
    bind_congr fun tbl => congrArg pure (Bool.eq_iff_iff.mpr
      (by rw [hasPkCollision_eq_true_iff]; simp only [decide_eq_true_eq, beq_iff_eq, Fin.lt_def]))]
  refine (pr_exists_pair_lt_fin_le (sampleHndlTables S P)
    (fun b₁ b₂ tbl => (tbl.kemKeys b₁).1 == (tbl.kemKeys b₂).1)
    (1 / (2 : ℝ≥0∞) ^ 255) fun b₁ b₂ hlt => ?_).trans_eq (div_two_mul_inv_pow_eq S.N_spk_tot 255)
  rw [evalDist_sampleHndlTables_kem_coins (g := fun kemKeys _ => pure ((kemKeys b₁).1 == (kemKeys b₂).1)),
    evalDist_bind_congr_of_mem_support _ _ _ (fun _ _ =>
      OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32) _),
    evalDist_sampleFinVec_pair_beq (sampleKemKeyGen P) Prod.fst hlt, evalDist_bind_true_eq_wp]
  exact OracleComp.ProgramLogic.wp_le_const_of_support (sampleKemKeyGen P) fun p₁ _ => hP.kem_coll_bound p₁.1

private theorem pr_hasEkCollision_le (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) :
    𝒟[sampleHndlTables S P >>= fun tbl => pure (hasEkCollision P tbl)] {true} ≤
      ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by
  rw [show (sampleHndlTables S P >>= fun tbl => pure (hasEkCollision P tbl)) =
      (sampleHndlTables S P >>= fun tbl => pure (decide (∃ s₁ s₂ : Fin S.N_send_tot, s₁ < s₂ ∧
        (P.x25519Base (tbl.ekSks s₁) == P.x25519Base (tbl.ekSks s₂)) = true))) from
    bind_congr fun tbl => congrArg pure (Bool.eq_iff_iff.mpr
      (by rw [hasEkCollision_eq_true_iff]; simp only [decide_eq_true_eq, beq_iff_eq, Fin.lt_def]))]
  refine (pr_exists_pair_lt_fin_le (sampleHndlTables S P)
    (fun s₁ s₂ tbl => P.x25519Base (tbl.ekSks s₁) == P.x25519Base (tbl.ekSks s₂))
    (1 / (2 : ℝ≥0∞) ^ 250) fun s₁ s₂ hlt => ?_).trans_eq (div_two_mul_inv_pow_eq S.N_send_tot 250)
  have hDrop : 𝒟[sampleHndlTables S P >>= fun tbl => pure (P.x25519Base (tbl.ekSks s₁) == P.x25519Base (tbl.ekSks s₂))] =
      𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        pure (P.x25519Base (ekSks s₁) == P.x25519Base (ekSks s₂))] := by
    unfold sampleHndlTables; simp only [bind_assoc, pure_bind]
    rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))]
    exact evalDist_bind_congr_of_mem_support _ _ _ fun _ _ => by
      rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32),
          OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)]
  rw [hDrop, evalDist_sampleFinVec_pair_beq sampleScalar32 P.x25519Base hlt, evalDist_bind_true_eq_wp]
  refine OracleComp.ProgramLogic.wp_le_const_of_support sampleScalar32 fun sk₁ _ =>
    le_trans ?_ (hP.ec_coll_bound (P.x25519Base sk₁))
  simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite]
  exact OracleComp.ProgramLogic.wp_mono sampleScalar32 fun sk₂ => by
    by_cases h : P.x25519Base sk₂ = P.x25519Base sk₁ <;> simp [h, beq_false_of_ne]

private theorem evalDist_sampleHndlTables_kem_at {S : Setup} (P : Primitives) (b : Fin S.N_spk_tot)
    (g : Bytes × Bytes → PairVecFn S Bytes → ProbComp Bool) :
    𝒟[sampleHndlTables S P >>= fun tbl => g (tbl.kemKeys b) tbl.kemCoins] =
      𝒟[sampleKemKeyGen P >>= fun kPair =>
          sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins => g kPair kemCoins] := by
  rw [evalDist_sampleHndlTables_kem_coins P (g := fun kk kc => g (kk b) kc)]
  simpa only [bind_map_left] using
    ((evalDist_sampleFinVec_eval (sampleKemKeyGen P) b).bind_left
      (fun kPair => sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kc => g kPair kc)).evalDist_eq

private theorem pr_hasCtCollision_le (S : Setup) (P : Primitives) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ) :
    𝒟[sampleHndlTables S P >>= fun tbl => pure (hasCtCollision P tbl)] {true} ≤
      ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
        (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
  let pairGoodCt (b : Fin S.N_spk_tot) (s₁ s₂ : Fin S.N_send_tot) (tbl : HndlTables S) : Bool :=
    match kemEncAt P tbl b s₁, kemEncAt P tbl b s₂ with
    | some (ss₁, ct₁), some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂ | _, _ => false
  let hasGoodCtColl (tbl : HndlTables S) : Bool :=
    decide (∃ b : Fin S.N_spk_tot,
      decide (∃ s₁ s₂ : Fin S.N_send_tot, s₁ < s₂ ∧ pairGoodCt b s₁ s₂ tbl = true) = true)
  let slotFail (k : Fin (S.N_spk_tot * S.N_send_tot)) (tbl : HndlTables S) : Bool :=
    let p := pairUnflat S k
    match kemEncAt P tbl p.1 p.2 with
    | none => false | some (ss, ct) => decide (P.kemDecaps (tbl.kemKeys p.1).2 ct ≠ some ss)
  let hasSlotFail (tbl : HndlTables S) : Bool :=
    decide (∃ k : Fin (S.N_spk_tot * S.N_send_tot), slotFail k tbl = true)
  have hSplit : 𝒟[sampleHndlTables S P >>= fun tbl => pure (hasCtCollision P tbl)] {true} ≤
      𝒟[sampleHndlTables S P >>= fun tbl => pure (hasGoodCtColl tbl)] {true} +
      𝒟[sampleHndlTables S P >>= fun tbl => pure (hasSlotFail tbl)] {true} := by
    simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite, ← OracleComp.ProgramLogic.wp_add]
    refine OracleComp.ProgramLogic.wp_mono (sampleHndlTables S P) fun tbl => ?_
    cases hc : hasCtCollision P tbl; · simp
    rcases (hasCtCollision_eq_true_iff P tbl).mp hc with ⟨b, s₁, s₂, hlt, ct, hc1, hc2⟩
    unfold kemCtAt at hc1 hc2
    cases h1 : kemEncAt P tbl b s₁ with | none => simp [h1] at hc1 | some p₁ =>
    cases h2 : kemEncAt P tbl b s₂ with | none => simp [h2] at hc2 | some p₂ =>
    rcases p₁ with ⟨ss₁, ct₁⟩; rcases p₂ with ⟨ss₂, ct₂⟩
    simp only [h1, h2, Option.map_some, Option.some.injEq] at hc1 hc2; subst hc1 hc2
    by_cases hss : ss₁ = ss₂
    · have hG : hasGoodCtColl tbl = true := by
        simp only [hasGoodCtColl, decide_eq_true_eq, Fin.lt_def, pairGoodCt]; exact ⟨b, s₁, s₂, hlt, by simp [h1, h2, hss]⟩
      simp [hG]
    · have hF : hasSlotFail tbl = true := by
        simp only [hasSlotFail, decide_eq_true_eq]
        by_cases hd1 : P.kemDecaps (tbl.kemKeys b).2 ct₂ = some ss₁
        · exact ⟨pairFlatIdx S b s₂, by
            dsimp only [slotFail]; rw [pairUnflat_pairFlatIdx, h2]
            simp only [decide_eq_true_eq, ne_eq]; intro hd2; exact hss (Option.some.inj (hd1.symm.trans hd2))⟩
        · exact ⟨pairFlatIdx S b s₁, by dsimp only [slotFail]; rw [pairUnflat_pairFlatIdx, h1]; simp [hd1]⟩
      simp [hF]
  have hGood : 𝒟[sampleHndlTables S P >>= fun tbl => pure (hasGoodCtColl tbl)] {true} ≤
      ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
        (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) := by
    refine (pr_exists_fin_le (sampleHndlTables S P)
      (fun b tbl => decide (∃ s₁ s₂ : Fin S.N_send_tot, s₁ < s₂ ∧ pairGoodCt b s₁ s₂ tbl = true)) _
      fun b => pr_exists_pair_lt_fin_le (sampleHndlTables S P) (pairGoodCt b) _ fun s₁ s₂ hlt => ?_).trans_eq
        (by rw [Nat.cast_mul, mul_assoc])
    let body (kPair : Bytes × Bytes) (r₁ r₂ : Bytes) : ProbComp Bool :=
      match P.kemEncaps kPair.1 r₁, P.kemEncaps kPair.1 r₂ with
      | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂) | _, _ => pure false
    have hBodyEq : ∀ kPair r₁ r₂,
        pure (match P.kemEncaps kPair.1 r₁, P.kemEncaps kPair.1 r₂ with
              | some (ss₁, ct₁), some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂ | _, _ => false) = body kPair r₁ r₂ :=
      fun kPair r₁ r₂ => by dsimp only [body]; cases P.kemEncaps kPair.1 r₁ <;> cases P.kemEncaps kPair.1 r₂ <;> rfl
    have hIdxLt : pairFlatIdx S b s₁ < pairFlatIdx S b s₂ := Nat.add_lt_add_left (Fin.lt_def.mp hlt) _
    dsimp only [pairGoodCt, kemEncAt]
    rw [evalDist_sampleHndlTables_kem_at P b (g := fun kPair kc =>
      pure (match P.kemEncaps kPair.1 (kc (pairFlatIdx S b s₁)), P.kemEncaps kPair.1 (kc (pairFlatIdx S b s₂)) with
            | some (ss₁, ct₁), some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂ | _, _ => false))]
    simp_rw [hBodyEq]
    rw [evalDist_bind_congr_of_mem_support (sampleKemKeyGen P) _ _ fun kPair _ => by
      simpa only [bind_map_left, Function.comp_def, bind_assoc, pure_bind] using
        ((evalDist_sampleFinVec_pair sampleCoins32 hIdxLt).bind_left
          (fun rPair : Bytes × Bytes => body kPair rPair.1 rPair.2)).evalDist_eq]
    exact pr_kemCt_goodColl_le P
  have hFail : 𝒟[sampleHndlTables S P >>= fun tbl => pure (hasSlotFail tbl)] {true} ≤
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
    refine pr_exists_fin_le (sampleHndlTables S P) slotFail δ fun k => ?_
    let b := (pairUnflat S k).1
    let failOf (kPair : Bytes × Bytes) (r : Bytes) : Bool :=
      match P.kemEncaps kPair.1 r with
      | none => false | some (ss, ct) => decide (P.kemDecaps kPair.2 ct ≠ some ss)
    have hDrop : 𝒟[sampleHndlTables S P >>= fun tbl => pure (slotFail k tbl)] =
        𝒟[sampleKemKeyGen P >>= fun kPair =>
          sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins => pure (failOf kPair (kemCoins k))] := by
      dsimp only [slotFail, kemEncAt, failOf]
      change 𝒟[sampleHndlTables S P >>= fun tbl =>
        pure (failOf (tbl.kemKeys b) (tbl.kemCoins (pairFlatIdx S b (pairUnflat S k).2)))] = _
      rw [pairFlatIdx_pairUnflat]
      exact evalDist_sampleHndlTables_kem_at P b (g := fun kPair kc => pure (failOf kPair (kc k)))
    rw [hDrop]
    have hMarg : 𝒟[sampleKemKeyGen P >>= fun kPair =>
        sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins => pure (failOf kPair (kemCoins k))] =
        𝒟[do let seed ← sampleRandom64; let r ← sampleCoins32; pure (kemHonestExchangeFails P seed r)] := by
      unfold sampleKemKeyGen; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_congr_of_mem_support sampleRandom64 _ _ fun seed _ => ?_
      have hF : ∀ r, failOf (P.kemKeyGen seed) r = kemHonestExchangeFails P seed r := fun r => by
        unfold failOf kemHonestExchangeFails; cases P.kemEncaps (P.kemKeyGen seed).1 r <;> simp
      simp_rw [hF]; apply EvalDistEq.evalDist_eq
      simpa only [bind_map_left] using (evalDist_sampleFinVec_eval sampleCoins32 k).bind_left
        fun r : Bytes => pure (kemHonestExchangeFails P seed r)
    rw [hMarg]; exact hδ
  exact hSplit.trans (add_le_add hGood hFail)

/-- Hop 0 → Hop 1 bound: transports `KeyInd1KeyHndlAdvantage S P A` to the static-collision-free
KEM hybrid `hndlKemHybridExp S P 0 A` at the cost of PQSPK PK, ephemeral EC, and honest KEM
ciphertext collision probabilities (with linear `(N_spk * N_send) * δ` correctness slack). -/
theorem hop1_hndl_bound (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ) (A : KeyIndAdversary S) :
    KeyInd1KeyHndlAdvantage S P A ≤
      𝒟[hndlKemHybridExp S P 0 A].boolBias +
        ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
        ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
  unfold KeyInd1KeyHndlAdvantage
  rw [evalDist_pqxdhKeyInd1KeyHndlExp_eq_core S P hP.toWellFormedKemδ A]
  have habort : 𝒟[hndlKemHybridExpCore S P 0 A].boolBias ≤
      𝒟[hndlKemHybridExp S P 0 A].boolBias +
        𝒟[sampleHndlTables S P >>= fun tbl => pure (badHndlTable P tbl)] {true} :=
    boolBias_abort_or_le (sampleHndlTables S P) (fun _ => false) (badHndlTable P) (hndlKemHybridExpCoreAt S P 0 A)
  have hor : ∀ {α : Type} (mx : ProbComp α) (p q : α → Bool),
      𝒟[mx >>= fun a => pure (p a || q a)] {true} ≤
        𝒟[mx >>= fun a => pure (p a)] {true} + 𝒟[mx >>= fun a => pure (q a)] {true} := fun mx p q => by
    simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite, ← OracleComp.ProgramLogic.wp_add]
    exact OracleComp.ProgramLogic.wp_mono mx fun a => by cases p a <;> cases q a <;> simp
  have hBad : 𝒟[sampleHndlTables S P >>= fun tbl => pure (badHndlTable P tbl)] {true} ≤
      ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
      ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
      (((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
        (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
       ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ) := by
    refine (hor _ (fun tbl => hasPkCollision tbl || hasEkCollision P tbl) (hasCtCollision P)).trans ?_
    refine (add_le_add (hor _ hasPkCollision (hasEkCollision P)) le_rfl).trans ?_
    gcongr
    · exact pr_hasPkCollision_le S P hP
    · exact pr_hasEkCollision_le S P hP
    · exact pr_hasCtCollision_le S P δ hδ
  have hLe := habort.trans (add_le_add le_rfl hBad)
  simpa only [add_assoc] using hLe

end Computational.Proofs.Hndl.Pqxdh.Hop1Collisions
