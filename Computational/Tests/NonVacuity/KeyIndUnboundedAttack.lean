/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.KeyInd1KeyReal
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import LibsignalBinary.UntrustedSpecs.E2E.Pqxdh
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3F
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.SignalPqxdh.CwfPrimitives
import VCVio.CryptoFoundations.SecExp.Measure

/-!
# An unbounded adversary breaks `KeyInd`

**Checked by Lean.** Sanity evidence that the one-key `KeyInd` games are not vacuous: an
adversary with unlimited computing power and six oracle queries wins
`KeyInd1KeyRealAdvantage` and `KeyInd1KeyRoAdvantage` with advantage at least `1 - 2^-256`.

The adversary attacks an unpartnered responder session. It initializes principals `0` and `1`,
obtains bundle `(1, 0)`, and recovers principal `0`'s identity scalar from its public key with
`Classical.epsilon`. This is the only step that needs unbounded computation (a discrete logarithm).
It then encapsulates to the bundle's Kyber key with fixed coins, sends `acceptNoOPK` to principal
`1` claiming principal `0` as sender with a fixed ephemeral key, tests the resulting responder
session, recomputes the handshake secrets itself, and asks the `roQuery` oracle for their key.
In the real world the tested key equals that key; in the random world they agree only if a fresh
uniform 32-byte root key collides with a fixed value.

The test session is fresh: the sender is an honest uncorrupted principal, no initiator session
exists (so the unpartnered clause applies), and the bundle's SPK was never revealed.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.NonVacuity.KeyIndUnboundedAttack

open SignalPqxdh OracleComp OracleSpec ENNReal MeasureTheory

/-! ## The adversary -/

/-- One `KeyInd` oracle query lifted into the adversary's oracle computation. -/
private def kiQuery {S : Setup} (q : KeyIndQuery S) :
    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse :=
  liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (Sum.inr q))

/-- Identity key carried by an `initPrinResp`, or `[]` for any other response. -/
private def ikOf : KeyIndResponse → Bytes
  | .initPrinResp ik _ => ik
  | _ => []

/-- Bundle carried by a `bundleResp`, or `default` for any other response. -/
private def bundleOf : KeyIndResponse → PreKeyBundleInput
  | .bundleResp b => b
  | _ => default

/-- Whether two responses are both `drKeyResp` with equal keys. -/
private def sameKey : KeyIndResponse → KeyIndResponse → Bool
  | .drKeyResp k₁, .drKeyResp k₂ => k₁ == k₂
  | _, _ => false

/-- Fixed 32-byte string used as KEM coins and as the ephemeral scalar. -/
private def zero32 : Bytes := List.replicate 32 0

/-- Some scalar whose X25519 public key is `pk`, if one exists. This is the step of the attack
that needs unbounded computation. -/
private noncomputable def dlog (P : Primitives) (pk : Bytes) : Bytes :=
  Classical.epsilon (fun s => P.x25519Base s = pk)

/-- KEM shared secret and ciphertext from encapsulating to `pk` with fixed coins. -/
private def encOut (P : Primitives) (pk : Bytes) : Bytes × Bytes :=
  (P.kemEncaps pk zero32).getD ([], [])

/-- Handshake header sent by the adversary: it claims sender identity key `ikA`, uses the fixed
ephemeral scalar `zero32`, and carries the KEM ciphertext for bundle `b`. -/
private def forgedHdr (P : Primitives) (ikA : Bytes) (b : PreKeyBundleInput) : HandshakeHdr :=
  { ikAPk := ikA, ekAPk := P.x25519Base zero32, spkId := b.spkId, opkId? := none,
    pqspkId := b.pqspkId, kemCt := (encOut P b.pqspkB).2 }

/-- Handshake secrets the responder derives from `forgedHdr`, recomputed by the adversary from
the recovered identity scalar of `ikA`, its own ephemeral scalar, and its own KEM secret. -/
private noncomputable def forgedSecrets (P : Primitives) (ikA : Bytes) (b : PreKeyBundleInput) :
    Bytes :=
  buildSecrets (P.x25519 (dlog P ikA) b.spkB) (P.x25519 zero32 b.ikB) (P.x25519 zero32 b.spkB)
    none (encOut P b.pqspkB).1

/-- Unbounded `KeyInd` adversary: forges a handshake from principal `0` to principal `1`, tests
the responder session, and compares the tested key with the oracle's key for the forged
handshake secrets. -/
private noncomputable def unboundedAdv (S : Setup) (P : Primitives) (hId : 1 < S.N_id)
    (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) : KeyIndAdversary S where
  run := do
    let r₁ ← kiQuery (.initPrin ⟨0, by omega⟩)
    let _ ← kiQuery (.initPrin ⟨1, hId⟩)
    let r₃ ← kiQuery (.genSPK ⟨1, hId⟩ ⟨0, hR⟩)
    let _ ← kiQuery (.acceptNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩ (forgedHdr P (ikOf r₁) (bundleOf r₃)))
    let r₅ ← kiQuery (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩))
    let r₆ ← kiQuery (.roQuery (forgedSecrets P (ikOf r₁) (bundleOf r₃)))
    pure (sameKey r₅ r₆)

/-- The adversary makes one `roQuery`, no send queries, one receive query, six queries in total
and five non-`roQuery` queries. -/
private theorem unboundedAdv_queryBounded (S : Setup) (P : Primitives) (hId : 1 < S.N_id)
    (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    QueryBounded (unboundedAdv S P hId hR hL) ⟨1, 0, 6, 5⟩ := by
  have hrecv : 0 < S.N_recv_tot := by
    unfold Setup.N_recv_tot Setup.N_opk_tot Setup.N_no_opk_tot Setup.N_spk_tot
    have : 0 < S.N_id * S.N_recv * S.N_no_opk := Nat.mul_pos (Nat.mul_pos (by omega) hR) hL
    omega
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨?_, ?_, ?_, ?_, ?_⟩) <;>
  · simp only [unboundedAdv, kiQuery]
    simp [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery, isKeyIndOnlineQuery,
      isGameQuery, hrecv]

/-! ## Probability helpers -/

/-- A uniform bound on the mass a continuation puts on `b`, over the support of the first
computation, bounds the mass of the bind. -/
private theorem evalDist_bind_le_of_support {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool)
    (b : Bool) {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, 𝒟[f a] {b} ≤ ε) :
    𝒟[mx >>= f] {b} ≤ ε := by
  have hp : ∀ (oa : ProbComp Bool), 𝒟[oa] {b} = Pr{let y ← oa}[y = b] := by
    intro oa
    simp only [prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton]
  rw [hp]
  exact prEvent_bind_le_of_forall_le_of_support mx f (· = b) fun a ha => (hp (f a)) ▸ h a ha

/-- A fresh uniform `DRKey` equals a fixed key with probability at most `2^-256`. -/
private theorem evalDist_sampleDRKey96_beq_le (dk : DRKey) :
    𝒟[sampleDRKey96 >>= fun r => pure (r == dk)] {true} ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  unfold sampleDRKey96
  simp only [bind_assoc, pure_bind]
  refine le_trans ?_ (SignalPqxdh.Security.AuthSubHops1to3.evalDist_sampleBytes32_beq_le dk.rootKey)
  refine Computational.Proofs.GameHop.Advantage.evalDist_bind_mono_prob_of_support _ _ _
    (MeasurableSet.singleton true) fun rk _ => ?_
  by_cases hrk : dk.rootKey = rk
  · rw [hrk, beq_self_eq_true]
    simp
  · have h0 : ∀ ck pk : Bytes,
        ({ rootKey := rk, chainKey := ck, pqrKey := pk } == dk) = false := by
      intro ck pk
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; exact hrk (by rw [← h])
    have hz : (dk.rootKey == rk) = false := by simpa using hrk
    simp only [hz, h0, bind_pure_comp]
    simp

/-- A Boolean computation whose support is `{a}` has the distribution of `pure a`. -/
private theorem evalDist_eq_pure_of_support (oa : ProbComp Bool) (a : Bool)
    (h : ∀ z ∈ support oa, z = a) : 𝒟[oa] = 𝒟[(pure a : ProbComp Bool)] := by
  rw [← bind_pure oa, OracleComp.evalDist_bind_congr_of_support oa pure (fun _ => pure a)]
  · exact OracleComp.evalDist_bind_const oa (pure a)
  · intro z hz; rw [h z hz]

/-- Comparing a fixed bit with a uniform bit gives a uniform bit. -/
private theorem evalDist_uniformBool_beq (b : Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun z => pure (b == z)] = 𝒟[($ᵗ Bool : ProbComp Bool)] := by
  cases b
  · simpa using ProbComp.evalDist_bind_not_uniformBool (fun z => (pure z : ProbComp Bool))
  · simp

/-- Simulating a game-oracle query followed by a continuation runs the oracle implementation on
the current state, then simulates the continuation on the returned state. -/
private theorem simulateQ_run_query_inr {ι : Type} {QSpec : OracleSpec.{0, 0} ι} {St α : Type}
    (impl : QueryImpl QSpec (StateT St ProbComp)) (gq : ι)
    (oa : (unifSpec + QSpec).Range (Sum.inr gq) → OracleComp (unifSpec + QSpec) α) (st : St) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inr gq)) >>= oa)).run st =
    ((impl gq).run st >>= fun y =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
        (oa y.1)).run y.2) := by
  simp [simulateQ_bind, StateT.run_bind]

/-! ## Hidden-bit rewrite -/

/-- End-of-game freshness check of `pqxdhKeyInd1KeyExpForHandshake`. -/
private def allTestedClean {S : Setup} (P : Primitives) (st : KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
    !s.tested || isKeyIndInitStillFresh P true st.principals st.spkBundles st.respSessions s) &&
  st.respSessions.all (fun r =>
    !r.tested || isKeyIndRespStillFresh P true st.principals st.spkBundles st.sessions r)

/-- Fixed-bit branch of `pqxdhKeyInd1KeyExpForHandshake`: the adversary's output when every
tested session is fresh, and a uniform coin otherwise. -/
private noncomputable def keyIndBranch (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (A : KeyIndAdversary S) (secb : Bool) : ProbComp Bool := do
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki
  let (b', finalSt) ← (simulateQ impl A.run).run (KeyIndState.empty S secb)
  if !(allTestedClean P finalSt) then
    $ᵗ Bool
  else
    pure b'

/-- The one-key `KeyInd` bias is the Boolean distance between the two fixed-bit branches. -/
private theorem boolBias_exp_eq_boolDist (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)) (A : KeyIndAdversary S) :
    𝒟[pqxdhKeyInd1KeyExpForHandshake S P ki A].boolBias =
      𝒟[keyIndBranch S P ki A true].boolDist 𝒟[keyIndBranch S P ki A false] := by
  have hExp :
      𝒟[pqxdhKeyInd1KeyExpForHandshake S P ki A] =
      𝒟[do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let z ← if secb then keyIndBranch S P ki A true else keyIndBranch S P ki A false
        return (secb == z)] := by
    unfold pqxdhKeyInd1KeyExpForHandshake keyIndBranch allTestedClean
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secb _ => ?_
    cases secb <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨b', finalSt⟩ _ => ?_
      split_ifs
      · exact (evalDist_uniformBool_beq _).symm
      · simp [Bool.beq_comm]
  rw [hExp, evalDist_boolBias_bind_uniformBool]

/-- Arithmetic of the final step: if the real branch never outputs `false` and the random branch
outputs `true` with probability at most `ε`, the Boolean distance is at least `1 - ε`. -/
private theorem one_sub_le_boolDist (real rand : ProbComp Bool) {ε : ℝ≥0∞}
    (hReal : 𝒟[real] {false} ≤ 0) (hRand : 𝒟[rand] {true} ≤ ε) :
    1 - ε ≤ 𝒟[real].boolDist 𝒟[rand] := by
  have hnot : false ∉ support real := by
    intro hf
    have hpos := (OracleComp.mem_support_iff_evalDist_singleton_pos _ _).mp hf
    exact absurd (le_antisymm hReal zero_le) (ne_of_gt hpos)
  have hpure : 𝒟[real] = 𝒟[(pure true : ProbComp Bool)] :=
    evalDist_eq_pure_of_support real true fun z hz => by
      cases z
      · exact absurd hz hnot
      · rfl
  have h1 : 𝒟[real] {true} = 1 := by rw [hpure]; simp
  unfold Measure.boolDist ENNReal.absDiff
  rw [h1]
  calc 1 - ε ≤ 1 - 𝒟[rand] {true} := tsub_le_tsub_left hRand 1
    _ ≤ (1 - 𝒟[rand] {true}) + (𝒟[rand] {true} - 1) := le_self_add

/-! ## The simulation walk -/

/-- One-key principal entry for identity scalar `sk`. -/
private def prinEntry (P : Primitives) (sk : Bytes) : PrincipalEntry :=
  { secIKA0 := sk, ikAPk := P.x25519Base sk, secIKAsign := sk, ikSignPk := P.x25519Base sk,
    corrupted := false }

/-- `initPrin u` on a fresh index samples an identity scalar and records its one-key entry. -/
private theorem initPrin_support (S : Setup) (P : Primitives) (u : Fin S.N_id)
    (st : KeyIndState S) (hfresh : st.principals.any (fun (idx, _) => idx == u.val) = false)
    (z : KeyIndResponse × KeyIndState S)
    (hz : z ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run st)) :
    ∃ sk, z = (.initPrinResp (P.x25519Base sk) (P.x25519Base sk),
      { st with principals := (u.val, prinEntry P sk) :: st.principals }) := by
  unfold pqxdhKeyIndImpl1KeyReal at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hfresh, Bool.false_eq_true, ↓reduceIte,
    StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨sk, _, rfl⟩ := hz
  exact ⟨sk, rfl⟩

/-- Support of a probabilistic computation lifted into the game's state monad: the state is
unchanged and the value is in the support of the underlying computation. -/
private theorem mem_support_liftRun {S : Setup} {α : Type} (oa : ProbComp α) (st : KeyIndState S)
    (z : α × KeyIndState S)
    (hz : z ∈ support ((MonadLift.monadLift oa : StateT (KeyIndState S) ProbComp α).run st)) :
    z.1 ∈ support oa ∧ z.2 = st := by
  have hrun : (MonadLift.monadLift oa : StateT (KeyIndState S) ProbComp α).run st =
      oa >>= fun a => pure (a, st) := rfl
  rw [hrun] at hz
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨ha, rfl⟩

/-- Bundle entry produced by `genSPK` from its sampled values, for signing scalar `sigSk`. -/
private def bundleEntry (P : Primitives) (sigSk spkSk rSpk seed rPq : Bytes) : SpkBundleEntry :=
  { spkSk := spkSk, spkPk := P.x25519Base spkSk,
    spkSig := P.sigSign sigSk (encodeEC (P.x25519Base spkSk)) rSpk,
    pqspkSk := (P.kemKeyGen seed).2, pqspkPk := (P.kemKeyGen seed).1,
    pqspkSig := P.sigSign sigSk (encodeKEM (P.kemKeyGen seed).1) rPq }

/-- `genSPK u j` on a fresh slot of an initialized principal samples and records a bundle. -/
private theorem genSPK_support (useRo : Bool) (S : Setup) (P : Primitives) (u : Fin S.N_id)
    (j : Fin S.N_recv) (st : KeyIndState S) (e : PrincipalEntry)
    (hnew : st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
    (hfind : st.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e))
    (z : KeyIndResponse × KeyIndState S)
    (hz : z ∈ support ((pqxdhKeyIndImpl useRo S P (.genSPK u j)).run st)) :
    ∃ spkSk rSpk seed rPq,
      z = (.bundleResp
          { ikB := e.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
            spkSig := (bundleEntry P e.secIKAsign spkSk rSpk seed rPq).spkSig, opkB? := none,
            pqspkId := UInt32.ofNat j.val, pqspkB := (P.kemKeyGen seed).1,
            pqspkSig := (bundleEntry P e.secIKAsign spkSk rSpk seed rPq).pqspkSig },
        { st with spkBundles :=
            ((u.val, j.val), bundleEntry P e.secIKAsign spkSk rSpk seed rPq) :: st.spkBundles }) := by
  unfold pqxdhKeyIndImpl at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hnew, Bool.false_eq_true, ↓reduceIte,
    hfind] at hz
  simp only [sampleKemKeyGen, StateT.run_set, StateT.run_pure, pure_bind,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff, liftM, monadLift] at hz
  obtain ⟨⟨spkSk, s₁⟩, h₁, ⟨rSpk, s₂⟩, h₂, ⟨⟨pk, skk⟩, s₃⟩, h₃, ⟨rPq, s₄⟩, h₄, rfl⟩ := hz
  obtain ⟨_, rfl⟩ := mem_support_liftRun _ _ _ h₁
  obtain ⟨_, rfl⟩ := mem_support_liftRun _ _ _ h₂
  obtain ⟨h₃', rfl⟩ := mem_support_liftRun _ _ _ h₃
  obtain ⟨_, rfl⟩ := mem_support_liftRun _ _ _ h₄
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at h₃'
  obtain ⟨seed, _, hseed⟩ := h₃'
  have hs : P.kemKeyGen seed = (pk, skk) := by first | exact hseed | exact hseed.symm
  refine ⟨spkSk, rSpk, seed, rPq, ?_⟩
  simp only [bundleEntry, hs]

/-- Re-evaluating the handshake key derivation on the cache it returned gives the same key and
leaves the cache unchanged (both for real HKDF and for the lazy random oracle). -/
private theorem evalHkdfOrRo_idem (useRo : Bool) (P : Primitives) (cache : List (Bytes × DRKey))
    (s : Bytes) (p : DRKey × List (Bytes × DRKey))
    (hp : p ∈ support (evalHkdfOrRo useRo P cache s)) :
    evalHkdfOrRo useRo P p.2 s = pure p := by
  unfold evalHkdfOrRo at hp ⊢
  cases useRo with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp ⊢
    subst hp; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    cases hc : cache.find? (fun (s', _) => s' == s) with
    | some e =>
      rcases e with ⟨s', dk⟩
      simp only [hc, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp [hc]
    | none =>
      simp only [hc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨dk, _, rfl⟩ := hp
      simp

/-- A principal that is in the list is found by `findHonestPrincipal` on its own key. -/
private theorem findHonestPrincipal_isSome_of_mem (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (u : Nat) (e : PrincipalEntry)
    (hmem : (u, e) ∈ principals) :
    (findHonestPrincipal P principals e.ikAPk).isSome = true := by
  unfold findHonestPrincipal
  rw [List.find?_isSome]
  exact ⟨(u, e), hmem, by simp⟩

/-- If every principal is uncorrupted, any key matched by `findHonestPrincipal` is an honest
uncorrupted peer. -/
private theorem isHonestUncorruptedPeer_isSome_of_all_uncorrupted (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes)
    (hFind : (findHonestPrincipal P principals ikB).isSome = true)
    (hUncorr : ∀ p ∈ principals, p.2.corrupted = false) :
    (isHonestUncorruptedPeer P principals ikB).isSome = true := by
  unfold isHonestUncorruptedPeer
  unfold findHonestPrincipal at hFind ⊢
  cases h : principals.find? (fun (_, entry) => P.pow8 ikB == P.pow8 entry.ikAPk) with
  | none => simp [h] at hFind
  | some ke =>
    have hc : ke.2.corrupted = false := hUncorr ke (List.mem_of_find?_eq_some h)
    simp [hc]

/-- `acceptNoOPK` on a fresh slot, with an honest claimed sender, an accepting key schedule and a
decapsulating ciphertext, derives the handshake key, samples a random-world key, and records an
unpartnered responder session. -/
private theorem acceptNoOPK_run (useRo : Bool) (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (st : KeyIndState S)
    (eK : PrincipalEntry) (bE : SpkBundleEntry) (hdr : HandshakeHdr) (ss : Bytes)
    (hhdr : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) = true)
    (hused : st.usedRecvNoOPK = []) (hseen : st.seenKyberBaseKeys = []) (hsess : st.sessions = [])
    (hhon : (findHonestPrincipal P st.principals hdr.ikAPk).isSome = true)
    (hfk : st.principals.find? (fun (idx, _) => idx == k.val) = some (k.val, eK))
    (hfb : st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) = some ((k.val, j.val), bE))
    (hacc : ∃ dk, Model.acceptKeys P
      { ikBSk := eK.secIKA0, ikBPk := eK.ikAPk, spkBSk := bE.spkSk, spkBPk := bE.spkPk,
        opkBSk? := none, pqspkBSk := bE.pqspkSk, pqspkBPk := bE.pqspkPk, trustedPeer := true,
        replayOk := true, hdr := hdr } = some dk)
    (hdec : P.kemDecaps bE.pqspkSk hdr.kemCt = some ss) :
    (pqxdhKeyIndImpl useRo S P (.acceptNoOPK k j l hdr)).run st =
      (evalHkdfOrRo useRo P st.roCache
        (buildSecrets (P.x25519 bE.spkSk hdr.ikAPk) (P.x25519 eK.secIKA0 hdr.ekAPk)
          (P.x25519 bE.spkSk hdr.ekAPk) none ss) >>= fun p =>
        sampleDRKey96 >>= fun rand =>
          pure (.acceptFreshResp,
            { st with
              usedRecvNoOPK := [(k.val, j.val, l.val)]
              seenKyberBaseKeys := [(k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)]
              roCache := p.2
              respSessions :=
                { sid := .recvNoOPK k j l, respIkPk := eK.ikAPk, spkPk := bE.spkPk,
                  opkPk? := none, pqspkPk := bE.pqspkPk, hdr := hdr, senderHonest := true,
                  drKeyReal := p.1, drKeyRand := rand } :: st.respSessions })) := by
  obtain ⟨dk, hdk⟩ := hacc
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hhon
  have hkosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk = true := by
    simp [koskSenderOk, isGameIdKey, hx]
  unfold pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hhdr, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hused, List.contains_nil, hkosk, hfk, hfb, checkAndMarkKyberBaseKeySeen, hseen,
    hdk, hdec]
  simp only [hx, Option.isSome_some, recordKeyIndResp, hsess, List.find?_nil, StateT.run_bind,
    StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift, monadLift_self, liftM,
    bind_assoc, pure_bind]

/-- In both fixed-bit branches, the unbounded adversary's output on the wrong bit has small mass:
the real branch (`secb = true`) never outputs `false`, and the random branch (`secb = false`)
outputs `true` only when a fresh uniform root key collides with a fixed value. Generic over the
two one-key handshake oracles via the hypotheses `hInit`, `hOther`, and `hRo`. -/
private theorem branch_bound (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitives P) (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (hInit : ∀ u, ki (.initPrin u) = pqxdhKeyIndImpl1KeyReal S P (.initPrin u))
    (hOther : ∀ q, (∀ u, q ≠ .initPrin u) → (∀ s, q ≠ .roQuery s) → q ≠ .revealDhSecrets →
      ki q = pqxdhKeyIndImpl useRo S P q)
    (hRo : ∀ s (st : KeyIndState S), (ki (.roQuery s)).run st =
      (evalHkdfOrRo useRo P st.roCache s >>= fun p =>
        pure (.drKeyResp p.1, { st with roCache := p.2 })))
    (secb : Bool) :
    𝒟[keyIndBranch S P ki (unboundedAdv S P hId hR hL) secb] {!secb} ≤
      if secb then 0 else ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  unfold keyIndBranch unboundedAdv kiQuery
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₁ h₁ => ?_
  rw [hInit] at h₁
  obtain ⟨sk₀, rfl⟩ := initPrin_support S P ⟨0, by omega⟩ _ rfl _ h₁
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₂ h₂ => ?_
  rw [hInit] at h₂
  obtain ⟨sk₁, rfl⟩ := initPrin_support S P ⟨1, hId⟩ _ (by simp [KeyIndState.empty]) _ h₂
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₃ h₃ => ?_
  rw [hOther _ (by intro u; exact nofun) (by intro s; exact nofun) (by exact nofun)] at h₃
  obtain ⟨spkSk, rSpk, seed, rPq, rfl⟩ := genSPK_support useRo S P ⟨1, hId⟩ ⟨0, hR⟩ _
    (prinEntry P sk₁) (by simp [KeyIndState.empty]) (by simp [KeyIndState.empty]) _ h₃
  dsimp only
  simp only [ikOf, bundleOf]
  clear h₁ h₂ h₃
  -- KEM facts for the adversary's fixed-coin encapsulation.
  have hpk : (P.kemKeyGen seed).1.length = 1568 := (hP.kemKeyGen_valid seed).1
  obtain ⟨⟨ssA, ct⟩, henc⟩ :=
    Option.isSome_iff_exists.mp (hP.kemEncaps_isSome _ zero32 hpk (by simp [zero32]))
  have hdec := hP.kem_corr seed zero32 ssA ct henc
  have hct : ct.length = kyberCtLen := (hP.kemEncaps_len _ _ _ _ henc).2
  have hencOut : encOut P (P.kemKeyGen seed).1 = (ssA, ct) := by simp [encOut, henc]
  rw [simulateQ_run_query_inr, bind_assoc,
    hOther _ (by intro u; exact nofun) (by intro s; exact nofun) (by exact nofun),
    acceptNoOPK_run useRo S P _ _ _ _ (prinEntry P sk₁)
      (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq) _ ssA
      ?hhdr ?hused ?hseen ?hsess ?hhon ?hfk ?hfb ?hacc ?hdec]
  case hhdr => simp [forgedHdr, hP.x25519Base_len]
  case hused => rfl
  case hseen => rfl
  case hsess => rfl
  case hhon =>
    unfold findHonestPrincipal
    rw [List.find?_isSome]
    exact ⟨(0, prinEntry P sk₀), by simp [KeyIndState.empty], by simp [forgedHdr, prinEntry]⟩
  case hfk => simp [KeyIndState.empty]
  case hfb => simp [KeyIndState.empty]
  case hacc =>
    have hz : ∀ a b, P.x25519 a (P.x25519Base b) ≠ List.replicate 32 0 :=
      LibsignalBinary.UntrustedSpecs.E2E.Pqxdh.WellFormedPrimitives.x25519_base_ne_zero_any P hP
    unfold Model.acceptKeys
    generalize List.replicate 32 (0 : UInt8) = zz at hz ⊢
    simp [forgedHdr, bundleEntry, prinEntry, hP.x25519Base_len, hP.canon_base, hz, hencOut, hct,
      hdec, dhOptNonZero]
  case hdec => simp [bundleEntry, forgedHdr, hencOut, hdec]
  rw [bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun p hp => ?_
  rw [bind_assoc]
  simp only [pure_bind]
  -- The adversary's recomputed secrets are the responder's secrets.
  have hdl : P.x25519Base (dlog P (P.x25519Base sk₀)) = P.x25519Base sk₀ :=
    Classical.epsilon_spec (p := fun s => P.x25519Base s = P.x25519Base sk₀) ⟨sk₀, rfl⟩
  have hd1 : P.x25519 (dlog P (P.x25519Base sk₀)) (P.x25519Base spkSk) =
      P.x25519 spkSk (P.x25519Base sk₀) := by rw [hP.x25519_comm, hdl]
  have hd2 : P.x25519 zero32 (P.x25519Base sk₁) = P.x25519 sk₁ (P.x25519Base zero32) :=
    hP.x25519_comm _ _
  have hd3 : P.x25519 zero32 (P.x25519Base spkSk) = P.x25519 spkSk (P.x25519Base zero32) :=
    hP.x25519_comm _ _
  have hidem := evalHkdfOrRo_idem useRo P _ _ p hp
  have hT : ki (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩)) =
      pqxdhKeyIndImpl useRo S P (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩)) :=
    hOther _ (by intro u; exact nofun) (by intro s; exact nofun) (by exact nofun)
  have hHon : (isHonestUncorruptedPeer P [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
      (P.x25519Base sk₀)).isSome = true := by
    refine isHonestUncorruptedPeer_isSome_of_all_uncorrupted P _ _ ?_ ?_
    · exact findHonestPrincipal_isSome_of_mem P _ 0 (prinEntry P sk₀) (by simp)
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
  simp only [KeyIndState.empty, forgedHdr, bundleEntry, prinEntry, hencOut] at hidem ⊢
  rw [OracleComp.evalDist_bind_congr_of_support _ _
    (fun x => (pure (if secb then true else (x == p.1)) : ProbComp Bool)) ?hx]
  case hx =>
    intro x _
    rw [simulateQ_run_query_inr, hT]
    simp only [pqxdhKeyIndImpl, isKeyIndSessionTestable, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_set, StateT.run_pure, List.find?_nil, List.find?_cons,
      beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    rw [simulateQ_run_query_inr, hRo]
    simp only [forgedSecrets, hd1, hd2, hd3, hencOut, hidem, pure_bind, simulateQ_pure,
      StateT.run_pure]
    simp only [prinEntry] at hHon
    simp only [allTestedClean, isKeyIndRespStillFresh, isSpkRevealed, List.all_nil, List.all_cons,
      List.any_nil, List.any_cons, hHon]
    cases secb <;> simp [sameKey]
  cases secb
  · simpa using evalDist_sampleDRKey96_beq_le p.1
  · simp

/-- Generic form of the attack: for any one-key handshake oracle satisfying the delegation
hypotheses, the unbounded adversary has bias at least `1 - 2^-256`. -/
private theorem unboundedAdv_bias (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitives P) (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (hInit : ∀ u, ki (.initPrin u) = pqxdhKeyIndImpl1KeyReal S P (.initPrin u))
    (hOther : ∀ q, (∀ u, q ≠ .initPrin u) → (∀ s, q ≠ .roQuery s) → q ≠ .revealDhSecrets →
      ki q = pqxdhKeyIndImpl useRo S P q)
    (hRo : ∀ s (st : KeyIndState S), (ki (.roQuery s)).run st =
      (evalHkdfOrRo useRo P st.roCache s >>= fun p =>
        pure (.drKeyResp p.1, { st with roCache := p.2 }))) :
    1 - ENNReal.ofReal (1 / (2 : ℝ) ^ 256) ≤
      𝒟[pqxdhKeyInd1KeyExpForHandshake S P ki (unboundedAdv S P hId hR hL)].boolBias := by
  rw [boolBias_exp_eq_boolDist]
  refine one_sub_le_boolDist _ _ ?_ ?_
  · simpa using branch_bound useRo S P hP hId hR hL ki hInit hOther hRo true
  · simpa using branch_bound useRo S P hP hId hR hL ki hInit hOther hRo false

/-! ## Headline statements -/

/-- An adversary with unbounded computation and six oracle queries (one `roQuery`, one receive
query) wins the one-key real-HKDF `KeyInd` game with advantage at least `1 - 2^-256`, for every
well-formed primitive set and every setup with two principals, one bundle and one no-OPK receive
slot. So the computational bound on `KeyInd1KeyRealAdvantage` is not vacuous: it must use a
hardness assumption, and the only one this attack breaks is the discrete logarithm (inverted by
`Classical.epsilon`). -/
theorem keyInd1KeyRealAdvantage_unbounded_attack (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitives P) (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : KeyIndAdversary S, QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - ENNReal.ofReal (1 / (2 : ℝ) ^ 256) ≤ KeyInd1KeyRealAdvantage S P A := by
  refine ⟨unboundedAdv S P hId hR hL, unboundedAdv_queryBounded S P hId hR hL, ?_⟩
  refine unboundedAdv_bias false S P hP hId hR hL _ (fun _ => rfl) ?_ ?_
  · intro q h1 h2 h3
    cases q with
    | initPrin u => exact absurd rfl (h1 u)
    | roQuery s => exact absurd rfl (h2 s)
    | revealDhSecrets => exact absurd rfl h3
    | _ => rfl
  · intro s st
    simp [pqxdhKeyIndImpl1KeyReal, StateT.run_bind, StateT.run_get, StateT.run_set]

/-- The same unbounded adversary wins the one-key random-oracle `KeyInd` game with advantage at
least `1 - 2^-256`: the attack does not depend on the key derivation function, because the
adversary obtains the key for the forged handshake from the same oracle the game uses. -/
theorem keyInd1KeyRoAdvantage_unbounded_attack (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitives P) (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : KeyIndAdversary S, QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - ENNReal.ofReal (1 / (2 : ℝ) ^ 256) ≤ KeyInd1KeyRoAdvantage S P A := by
  refine ⟨unboundedAdv S P hId hR hL, unboundedAdv_queryBounded S P hId hR hL, ?_⟩
  refine unboundedAdv_bias true S P hP hId hR hL _ (fun _ => rfl) ?_ ?_
  · intro q h1 _ _
    cases q with
    | initPrin u => exact absurd rfl (h1 u)
    | _ => rfl
  · intro s st
    simp [pqxdhKeyIndImpl1KeyRo, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get,
      StateT.run_set]

end SignalPqxdh.NonVacuity.KeyIndUnboundedAttack
