/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecordsBridgePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.MacInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Refinement.X25519Covered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPcsTop
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpqrRkForgedMac
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.PQLeak

/-!
# Symbolic Pre-Key Session Start Execution and Matched-Prefix Extension

Steps `MatchedPrefix` across `Move.bobStart` for an accepting `session_recv_prekey` call given a
pre-key representation and handshake witness.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY.Libsignal.PQXDH (aliceAgreement)

cref_open
open DY DY.Comparse DY.DiffieHellman DY.Literal DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (SessionInfo hmac hkdfBlock2 litByte createChain kdfCk kdfRk
  chainKeyAt computeMac)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.CREF.TR
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-- The decoded key of `pk` is not equal to any honest `dhPk (randTerm i 32)`. -/
abbrev LitJunk (pk : DY.Bytes) : Prop := JunkTR pk

theorem lkk_kdfExtract_inj {s₁ i₁ s₂ i₂ : DY.Bytes}
    (h : KdfExtract.kdfExtract s₁ i₁ = KdfExtract.kdfExtract s₂ i₂) : s₁ = s₂ ∧ i₁ = i₂ :=
  CompTermAlgebra.kdfExtract_inj h

unseal DY.Bytes in
private theorem kdfExtract_ne_literal (s i : DY.Bytes) (b : ByteArray) :
    KdfExtract.kdfExtract s i ≠ Literal.literalToBytes b :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

theorem lkk_dhPk_inj {x y : DY.Bytes} (h : DY.DiffieHellman.dhPk x = DY.DiffieHellman.dhPk y) :
    x = y :=
  CompTermAlgebra.dhPk_inj h

private theorem dh_eq_of_ne_dhPk {X Y s s' : DY.Bytes} (hX : X ≠ DY.DiffieHellman.dhPk s')
    (h : DiffieHellman.dh Y s' = DiffieHellman.dh X s) : Y = X ∧ s' = s := by
  by_cases hs : s' = s
  · subst hs; refine ⟨?_, rfl⟩
    have hpack := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF X
    rcases hx : X.view? DY.DiffieHellman.DhPk.SubF with _ | ⟨⟨a⟩⟩
    · have hpackY := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF Y
      rcases hy : Y.view? DY.DiffieHellman.DhPk.SubF with _ | ⟨⟨a'⟩⟩
      · have hv := congrArg (·.view? DY.DiffieHellman.Dh.SubF) h
        dsimp only [dh, CanDH.dh] at hv; rw [hx, hy] at hv
        simp only [BytesView.view_pack, Option.some.injEq, Dh.SubF.mk.injEq] at hv; exact hv.1
      · rw [hy] at hpackY; have hY : Y = dhPk a' := hpackY.symm; subst hY
        rcases CompTermAlgebra.dh_eq_dh_dhPk_cases h.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          (simp only [dhPk, CanDH.dhPk, BytesView.view_pack] at hx; cases hx)
    · rw [hx] at hpack; have hXeq : X = dhPk a := hpack.symm; subst hXeq
      rcases CompTermAlgebra.dh_eq_dh_dhPk_cases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd (h2 ▸ rfl) hX
  · exact absurd (CompTermAlgebra.dh_eq_of_sk_ne hs h).2 hX

/-! ## Forged-MAC and seed knowledge inversions -/

/-- On a reachable trace, attacker knowledge of `(trMsgKeys pqSalt (kdfCk ck).2).macKey` implies
attacker knowledge of `(kdfCk ck).2`. -/
theorem seed_known_of_macKey_known_tr {T : ExecTrace} (hT : ReachableTrace T)
    {pqSalt ck : DY.Bytes} (hmk : ((trMsgKeys pqSalt (kdfCk ck).2).macKey).AttackerKnows T) :
    ((kdfCk ck).2).AttackerKnows T := by
  dsimp only [trMsgKeys, hkdfBlock2, hmac] at hmk
  rcases kdfInputValidTR_of_attackerKnows_reachable hT hmk with
    ⟨hprk, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
  · rcases kdfInputValidTR_of_attackerKnows_reachable hT hprk with
      ⟨_, hseed⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
    · exact hseed
    · exact absurd h01 (kdfExtract_ne_literal _ _ _)
    · exact absurd h02 (kdfExtract_ne_literal _ _ _)
    · exact absurd hwr1 (kdfExtract_ne_concat _ _ _ _)
    · exact hwr2.ne_kdfExtract.elim
  · exact absurd h01 (concat_ne_literal _ _ _)
  · exact absurd h02 (concat_ne_literal _ _ _)
  · exact absurd (CompTermAlgebra.concat_inj hwr1).2 (concat_ne_literal _ _ _)
  · exact hwr2.ne_whisperMessageKeys.elim

private theorem ratchetKey_honest_or_macKey_known_tr {T : ExecTrace} (hT : ReachableTrace T)
    {t pqSalt seed peerIk myIk : DY.Bytes} {msg : TRSignalMsg}
    (ht : t.AttackerKnows T) (hparse : parseTrSignalMsg t = some msg)
    (hmacEq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey peerIk myIk msg.wire) :
    (∃ ts : Nat, msg.ratchetKey = dhPk (randTerm ts 32)) ∨
    ((trMsgKeys pqSalt seed).macKey).AttackerKnows T := by
  obtain ⟨x₀, hsplit, _, hpack, hrk_eq, _, _⟩ := parseTrSignalMsg_unpack hparse
  have hsp_ak := Concat.attacker_knows_split t (t.length - Trunc.trunc8Length) T ht
  rw [hsplit] at hsp_ak
  have hmac_ak : msg.mac.AttackerKnows T := hsp_ak.2
  rw [hmacEq] at hmac_ak; unfold computeMac at hmac_ak
  rcases truncInputValidTRStrong_of_attackerKnows_reachable hT hmac_ak with
    hinp_ak | ⟨_, _, _, _, _, _, _, _, _, t_s, _, _, _, hinp_eq, _, _, ha_eq, _, _, _, _⟩
  · right; unfold hmac at hinp_ak
    rcases kdfInputValidTR_of_attackerKnows_reachable hT hinp_ak with
      ⟨hmk, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
    · exact hmk
    · exact absurd h01 (concat_ne_literal _ _ _)
    · exact absurd h02 (concat_ne_literal _ _ _)
    · exact absurd (CompTermAlgebra.concat_inj hwr1).2 (concat_ne_literal _ _ _)
    · rw [hpack] at hwr2; exact hwr2.ne_trWireMsg.elim
  · left; unfold hmac at hinp_eq
    have hwire := (CompTermAlgebra.concat_inj
      (CompTermAlgebra.concat_inj (CompTermAlgebra.kdfExtract_inj hinp_eq).2).2).2
    have hx₀_eq := trWireMsg_pack_inj (hpack.symm.trans hwire)
    exact ⟨t_s, (hrk_eq.trans (congrArg TrWire.TrWireMsg.SubF.senderRatchetKey hx₀_eq)).trans
      (by rw [ha_eq])⟩

theorem seed_known_of_forgedMac_tr {T : ExecTrace} (hT : ReachableTrace T)
    {t pqSalt ck peerIk myIk : DY.Bytes} {msg : TRSignalMsg}
    (ht : t.AttackerKnows T) (hparse : parseTrSignalMsg t = some msg)
    (hmacEq : msg.mac = computeMac (trMsgKeys pqSalt (kdfCk ck).2).macKey peerIk myIk msg.wire)
    (hj : LitJunk msg.ratchetKey) :
    ((kdfCk ck).2).AttackerKnows T := by
  rcases ratchetKey_honest_or_macKey_known_tr hT ht hparse hmacEq with ⟨ts, hts⟩ | hmk
  · exact absurd (by rw [hts, CompTermAlgebra.x25519Key_dhPk]) (hj ts)
  · exact seed_known_of_macKey_known_tr hT hmk

theorem seed_known_of_forgedMac_variant_tr {T : ExecTrace} (hT : ReachableTrace T)
    {t pqSalt ck peerIk myIk : DY.Bytes} {msg : TRSignalMsg} {x : DY.X25519.Variant.SubF DY.Bytes}
    (ht : t.AttackerKnows T) (hparse : parseTrSignalMsg t = some msg)
    (hmacEq : msg.mac = computeMac (trMsgKeys pqSalt (kdfCk ck).2).macKey peerIk myIk msg.wire)
    (hVar : msg.ratchetKey.view? DY.X25519.Variant.SubF = some x) :
    ((kdfCk ck).2).AttackerKnows T := by
  rcases ratchetKey_honest_or_macKey_known_tr hT ht hparse hmacEq with ⟨ts, hts⟩ | hmk
  · rw [hts, CompTermAlgebra.view_variant_dhPk] at hVar; cases hVar
  · exact seed_known_of_macKey_known_tr hT hmk

theorem seedKnownCasesTR {T : ExecTrace} (hT : ReachableTrace T) {ck : DY.Bytes}
    (h : ((kdfCk ck).2).AttackerKnows T) :
    ck.AttackerKnows T ∨ ∃ j ses pk n rIdx src,
      T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (kdfCk ck).2 rIdx src) j := by
  dsimp only [kdfCk, hmac] at h
  rcases kdfInputValidTR_of_attackerKnows_reachable hT h with
    ⟨hck, _⟩ | ⟨_, hlog⟩ | h02 | hwr1 | ⟨_, hwr2⟩
  · exact .inl hck
  · exact .inr hlog
  · exact absurd (CompTermAlgebra.litByte_inj h02) (by decide)
  · exact absurd hwr1 (concat_ne_literal _ _ _).symm
  · exact hwr2.ne_literal.elim

@[expose] def StoredCkTR (T : ExecTrace) (x : DY.Bytes) : Prop :=
  ∃ p st i, TRStateStoredAt p st i T ∧ (st.cks = x ∨ ∃ c ∈ st.recv, c.chainKey = x)

@[expose] def CkKnownCasesTRP : Prop :=
  ∀ {T : ExecTrace}, ReachableTrace T → ∀ {ck : DY.Bytes}, ((kdfCk ck).1).AttackerKnows T →
    ck.AttackerKnows T ∨ StoredCkTR T (kdfCk ck).1

/-! ## Chain-base algebra and trace invariant `SInvTR` -/

@[expose] def ChainBaseTR (pk b : DY.Bytes) : Prop :=
  (∃ i n, b = randTerm i n) ∨
  (∃ rk t, b = (createChain rk pk (randTerm t 32)).2) ∨
  (∃ ikA ikB pqpk opk t e, b = (aliceAgreement ikA (randTerm t 32) ikB pk pqpk opk e).2.ck)

private theorem chainBase_root {pk b : DY.Bytes} (hb : ChainBaseTR pk b) :
    CompRatchet.IsChainRoot b := by
  rcases hb with ⟨i, n, rfl⟩ | ⟨rk, t, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · exact CompRatchet.isChainRoot_mkRand i n
  · exact CompRatchet.isChainRoot_createChain_snd rk pk (randTerm t 32)
  · exact CompRatchet.isChainRoot_pqxdhKdf_ck _

theorem chainKeyAt_base_inj_tr {pk pk' b b' : DY.Bytes} {k k' : Nat}
    (hb : ChainBaseTR pk b) (hb' : ChainBaseTR pk' b') (h : chainKeyAt b' k' = chainKeyAt b k) :
    k' = k ∧ b' = b :=
  let ⟨hb_eq, hk_eq⟩ := CompRatchet.chainKeyAt_root_inj (chainBase_root hb') (chainBase_root hb) h
  ⟨hk_eq, hb_eq⟩

theorem createChain_snd_litJunk_tr {rk pk rk' pk' : DY.Bytes} {t t' : Nat} (hj : LitJunk pk)
    (h : (createChain rk' pk' (randTerm t' 32)).2 = (createChain rk pk (randTerm t 32)).2) :
    rk' = rk ∧ DY.X25519.normalizeX25519Key pk' = DY.X25519.normalizeX25519Key pk ∧
      randTerm t' 32 = randTerm t 32 := by
  dsimp only [createChain, DY.X25519.agree, kdfRk, hkdfBlock2, hmac] at h
  obtain ⟨hrk, hdh⟩ := CompTermAlgebra.kdfExtract_inj (CompTermAlgebra.kdfExtract_inj h).1
  obtain ⟨hX, hs⟩ := dh_eq_of_ne_dhPk (hj t') hdh
  exact ⟨hrk, hX, hs⟩

theorem aliceAgreement_ck_litJunk_tr {ikA ikB pk pqpk e ikA' ikB' pk' pqpk' e' : DY.Bytes}
    {opk opk' : Option DY.Bytes} {t t' : Nat} (hj : LitJunk pk)
    (h : (aliceAgreement ikA' (randTerm t' 32) ikB' pk' pqpk' opk' e').2.ck =
         (aliceAgreement ikA (randTerm t 32) ikB pk pqpk opk e).2.ck) :
    DY.X25519.normalizeX25519Key pk' = DY.X25519.normalizeX25519Key pk ∧
      randTerm t' 32 = randTerm t 32 := by
  obtain ⟨_, _, hdh, _, _, _⟩ := CompTermAlgebra.pqxdhIkm_inj_kem (CompTermAlgebra.pqxdhKdf_ck_inj h)
  exact dh_eq_of_ne_dhPk (hj t') hdh

@[expose] def GoodTR (tr : ExecTrace) (pk b : DY.Bytes) : Prop :=
  LitJunk pk → pk.AttackerKnows tr ∧ b.AttackerKnows tr

@[expose] def ChainOKTR (tr : ExecTrace) (pk ck : DY.Bytes) : Prop :=
  ∃ b k, ck = chainKeyAt b k ∧ GoodTR tr pk b ∧ ChainBaseTR pk b

@[expose] def CksOKTR (st : TRState) : Prop :=
  (∃ i n k, st.cks = chainKeyAt (randTerm i n) k) ∨
  ∃ rk pk k, st.cks = chainKeyAt (createChain rk pk st.dhs).2 k ∧
    st.rk = (createChain rk pk st.dhs).1

structure SInvTR (tr : ExecTrace) : Prop where
  recv : ∀ p st i, TRStateStoredAt p st i tr → ∀ c ∈ st.recv,
    ChainOKTR tr c.ratchetKey c.chainKey ∨
    ∃ ikA ikB pqpk opk t e,
      c.chainKey = (aliceAgreement ikA (randTerm t 32) ikB c.ratchetKey pqpk opk e).2.ck
  skip : ∀ s pk n seed rIdx src j,
    tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) j →
    ∃ ck, seed = (kdfCk ck).2 ∧ ChainOKTR tr pk ck
  cks : ∀ p st i, TRStateStoredAt p st i tr → CksOKTR st

theorem GoodTR.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {pk b : DY.Bytes} (h : GoodTR tr pk b) :
    GoodTR tr' pk b := fun hj =>
  ⟨DY.Bytes.AttackerKnows_le _ _ _ hle (h hj).1, DY.Bytes.AttackerKnows_le _ _ _ hle (h hj).2⟩

theorem ChainOKTR.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {pk ck : DY.Bytes}
    (h : ChainOKTR tr pk ck) : ChainOKTR tr' pk ck :=
  let ⟨b, k, hck, hg, hb⟩ := h; ⟨b, k, hck, hg.mono hle, hb⟩

private theorem ak_chainKeyAt {tr : ExecTrace} :
    ∀ (k : Nat) {ck : DY.Bytes}, ck.AttackerKnows tr → (chainKeyAt ck k).AttackerKnows tr
  | 0, _, h => h
  | k + 1, _, h => ak_chainKeyAt k (KdfExtract.attacker_knows_kdfExtract _ (litByte 0x02) tr h
      (Literal.attacker_knows_literalToBytes _ tr))

theorem ChainOKTR.known {tr : ExecTrace} {pk ck : DY.Bytes} (h : ChainOKTR tr pk ck)
    (hj : LitJunk pk) : pk.AttackerKnows tr ∧ ck.AttackerKnows tr :=
  let ⟨_, k, hck, hg, _⟩ := h; ⟨(hg hj).1, hck ▸ ak_chainKeyAt k (hg hj).2⟩

theorem skippedSeedKnownTR_of_sinv {tr : ExecTrace} (hI : SInvTR tr)
    {evIdx : Nat} {ses : SessionInfo} {pk : DY.Bytes} {n : UInt32} {seed : DY.Bytes}
    {rIdx src : Nat}
    (hlog : tr.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx src) evIdx)
    (hj : LitJunk pk) :
    pk.AttackerKnows tr ∧ seed.AttackerKnows tr := by
  obtain ⟨ck, rfl, hok⟩ := hI.skip ses pk n seed rIdx src evIdx hlog
  obtain ⟨hpk, hck⟩ := hok.known hj
  exact ⟨hpk, KdfExtract.attacker_knows_kdfExtract ck (litByte 0x01) tr hck
    (Literal.attacker_knows_literalToBytes _ tr)⟩

section SInvReach

open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.PQXDH (PQXDHEvent BundleHandles BobKeyHandles PreKeyMsgHandles)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE PQEvE TREvE CEvE TREntry TRStEntry
  TRStateStoredAt PQXDHStoredAt trStateStoredAt_append_other trStateStoredAt_append_same
  eventLoggedAt_append_other eventLoggedAt_append_same)
open Symbolic.Swarm.COMPOSED.CompRatchet
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

/-! ## Root-key depth invariant -/

/-- Root-key depth matches `2 * st.rIdx + 2` on every stored state in the composed model. -/
def DepthTR (tr : ExecTrace) : Prop :=
  ∀ p st i, TRStateStoredAt p st i tr → saltDepth st.rk = 2 * st.rIdx + 2

theorem depthTR_reachable {tr : ExecTrace} (hreach : ReachableTrace tr) : DepthTR tr := by
  intro p st i hst
  obtain ⟨_, _, _, ⟨_, ikm, _, _, hrk, _, _⟩, _⟩ := (compScheduleInv_reachable hreach).stateOK p st i hst
  rw [hrk.saltDepth_eq, saltDepth_pqxdhKdf_rk]; omega

/-! ## Algebra, `ChainOKTR`, and fresh-seed helpers -/

private theorem lks_randTerm_ne_createChain_snd (i n : Nat) (rk pk sk : DY.Bytes) :
    randTerm i n ≠ (createChain rk pk sk).2 := fun h => by
  have h1 : saltDepth (randTerm i n) = 0 := saltDepth_mkRand i n
  have h2 := saltDepth_createChain_snd rk pk sk
  rw [h, h2] at h1; omega

private theorem lks_randTerm_ne_pqxdhKdf_ck (i n : Nat) (ikm : DY.Bytes) :
    randTerm i n ≠ (DY.Libsignal.PQXDH.pqxdhKdf ikm).ck := fun h => by
  have h1 : saltDepth (randTerm i n) = 0 := saltDepth_mkRand i n
  have h2 := saltDepth_pqxdhKdf_ck ikm
  rw [h, h2] at h1; omega

private theorem lks_chainOK_kdfCk_fst {tr : ExecTrace} {pk ck : DY.Bytes}
    (h : ChainOKTR tr pk ck) : ChainOKTR tr pk (kdfCk ck).1 :=
  let ⟨b, k, hck, hg, hb⟩ := h
  ⟨b, k + 1, by rw [hck, chainKeyAt_succ_eq_kdfCk_fst], hg, hb⟩

private theorem lks_mem_setRecvChain {recv : List RecvChain} {c' x : RecvChain}
    (hx : x ∈ setRecvChain recv c') : x = c' ∨ x ∈ recv := by
  unfold setRecvChain at hx; rw [List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx; split <;> [exact .inl rfl; exact .inr hc]

private theorem lks_consumeMessageKey_eq {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) :
    seed = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).2 ∧
    c'.chainKey = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).1 ∧
    c'.ratchetKey = c.ratchetKey := by
  unfold consumeMessageKey at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  injection h with hPair; injection hPair with hs hC; subst hs hC; exact ⟨rfl, rfl, rfl⟩

private theorem lks_ratchetKey_known_of_parse {t : DY.Bytes} {msg : TRSignalMsg} {tr : ExecTrace}
    (ht : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg) :
    msg.ratchetKey.AttackerKnows tr := by
  obtain ⟨x₀, hsplit, _, hpack, hrk_eq, _, _⟩ := parseTrSignalMsg_unpack hparse
  have hsp_ak := Concat.attacker_knows_split t (t.length - Trunc.trunc8Length) tr ht
  rw [hsplit] at hsp_ak
  have hwire_ak : msg.wire.AttackerKnows tr := hsp_ak.1
  rw [hpack] at hwire_ak
  have htrw : x₀.pack = TrWire.trWireMsg x₀.version x₀.senderRatchetKey x₀.counter
      x₀.previousCounter x₀.ciphertext x₀.pqRatchet x₀.encodingVariation := rfl
  rw [htrw] at hwire_ak; rw [hrk_eq]
  exact (TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr hwire_ak).1

private theorem lks_stored_dhs_rand {tr : ExecTrace} (hD : CompDhsOriginInv tr)
    {p : Participant} {st : TRState} {i : Nat} (hst : TRStateStoredAt p st i tr) :
    ∃ t : Nat, st.dhs = randTerm t 32 :=
  let ⟨t, _, ht⟩ := hD.dhs_rand st.dhs (st.sessionInfo p) st.rIdx (.inl ⟨st, i, hst, rfl, rfl, rfl⟩)
  ⟨t, ht⟩

private theorem lks_chainOK_createChain_known {tr : ExecTrace} {pk₀ rk pk : DY.Bytes} {t₀ m : Nat}
    (hj : LitJunk pk) (h : ChainOKTR tr pk₀ (chainKeyAt (createChain rk pk (randTerm t₀ 32)).2 m)) :
    (createChain rk pk (randTerm t₀ 32)).2.AttackerKnows tr := by
  obtain ⟨b, k, hck, hg, hb⟩ := h
  obtain ⟨_, hb_eq⟩ := chainKeyAt_base_inj_tr (.inr (.inl ⟨rk, t₀, rfl⟩)) hb hck.symm
  rcases hb with ⟨i, n, rfl⟩ | ⟨rk', t', rfl⟩ | ⟨ikA, ikB, pqpk, opk, t', e, rfl⟩
  · exact absurd hb_eq (lks_randTerm_ne_createChain_snd i n rk pk (randTerm t₀ 32))
  · obtain ⟨_, hx, _⟩ := createChain_snd_litJunk_tr hj hb_eq
    rw [← hb_eq]; exact (hg fun i ha => hj i (hx ▸ ha)).2
  · exact absurd hb_eq (pqxdhKdf_ck_ne_createChain_snd _ rk pk (randTerm t₀ 32))

private theorem lks_chainOK_alice_known {tr : ExecTrace}
    {pk₀ ikA ikB pk pqpk e : DY.Bytes} {opk : Option DY.Bytes} {t₀ m : Nat} (hj : LitJunk pk)
    (h : ChainOKTR tr pk₀ (chainKeyAt (aliceAgreement ikA (randTerm t₀ 32) ikB pk pqpk opk e).2.ck m)) :
    (aliceAgreement ikA (randTerm t₀ 32) ikB pk pqpk opk e).2.ck.AttackerKnows tr := by
  obtain ⟨b, k, hck, hg, hb⟩ := h
  obtain ⟨_, hb_eq⟩ := chainKeyAt_base_inj_tr (.inr (.inr ⟨ikA, ikB, pqpk, opk, t₀, e, rfl⟩)) hb hck.symm
  rcases hb with ⟨i, n, rfl⟩ | ⟨rk', t', rfl⟩ | ⟨ikA', ikB', pqpk', opk', t', e', rfl⟩
  · exact absurd hb_eq (lks_randTerm_ne_pqxdhKdf_ck i n _)
  · exact absurd hb_eq.symm (pqxdhKdf_ck_ne_createChain_snd _ rk' pk₀ (randTerm t' 32))
  · obtain ⟨hx, _⟩ := aliceAgreement_ck_litJunk_tr hj hb_eq
    rw [← hb_eq]; exact (hg fun i ha => hj i (hx ▸ ha)).2

private theorem lks_freshSeed_of_chainBase {tr₀ : ExecTrace} (hCk : CkKnownCasesTRP)
    (hreach : ReachableTrace tr₀) (hI : SInvTR tr₀)
    {base : DY.Bytes} (hno_cks : ∀ p st i, TRStateStoredAt p st i tr₀ →
      ∀ k, st.cks = chainKeyAt base (k + 1) → False)
    (hrecv_ok : ∀ pk₀ m, ChainOKTR tr₀ pk₀ (chainKeyAt base m) → base.AttackerKnows tr₀)
    (n : Nat) (h : (kdfCk (chainKeyAt base n)).2.AttackerKnows tr₀) :
    base.AttackerKnows tr₀ := by
  have step : ∀ m, (chainKeyAt base m).AttackerKnows tr₀ → base.AttackerKnows tr₀ := by
    intro m; induction m with
    | zero => exact id
    | succ m ih =>
      intro hm; rw [chainKeyAt_succ_eq_kdfCk_fst] at hm
      rcases hCk hreach hm with h' | ⟨p, st, i, hst, hcks | ⟨c, hc, hcc⟩⟩
      · exact ih h'
      · exact False.elim (hno_cks p st i hst m (by rwa [chainKeyAt_succ_eq_kdfCk_fst]))
      · rcases hI.recv p st i hst c hc with hok | ⟨_, _, _, _, _, _, hck_eq⟩
        · exact hrecv_ok _ (m + 1) (by rw [chainKeyAt_succ_eq_kdfCk_fst, ← hcc]; exact hok)
        · exact False.elim (isChainRoot_pqxdhKdf_ck _ _ (hck_eq.symm.trans hcc))
  rcases seedKnownCasesTR hreach h with h' | ⟨_, _, _, _, _, _, hl⟩
  · exact step n h'
  · obtain ⟨ck, hseed, hok⟩ := hI.skip _ _ _ _ _ _ _ hl
    exact hrecv_ok _ n (by rwa [← (lkk_kdfExtract_inj hseed).1] at hok)

private theorem lks_freshSeed_createChain {tr₀ : ExecTrace} (hCk : CkKnownCasesTRP)
    (hreach : ReachableTrace tr₀) (hI : SInvTR tr₀) (hD : CompDhsOriginInv tr₀)
    {rk₀ pk : DY.Bytes} {t₀ : Nat} (hj : LitJunk pk)
    (hno_cks : ∀ p st i rk' pk', TRStateStoredAt p st i tr₀ →
      st.rk = (createChain rk' pk' st.dhs).1 → st.dhs = randTerm t₀ 32 → rk' = rk₀ → False)
    (n : Nat) (h : (kdfCk (chainKeyAt (createChain rk₀ pk (randTerm t₀ 32)).2 n)).2.AttackerKnows tr₀) :
    (createChain rk₀ pk (randTerm t₀ 32)).2.AttackerKnows tr₀ :=
  lks_freshSeed_of_chainBase hCk hreach hI (fun p st i hst _ hcks => by
      rcases hI.cks p st i hst with ⟨i', n', k, hk⟩ | ⟨rk', pk', k, hk, hr⟩
      · obtain ⟨_, hb_eq⟩ := chainKeyAt_base_inj_tr (pk' := pk)
          (.inr (.inl ⟨rk₀, t₀, rfl⟩)) (.inl ⟨i', n', rfl⟩) (hk ▸ hcks)
        exact lks_randTerm_ne_createChain_snd i' n' rk₀ pk (randTerm t₀ 32) hb_eq
      · obtain ⟨t, ht⟩ := lks_stored_dhs_rand hD hst
        obtain ⟨_, hb⟩ := chainKeyAt_base_inj_tr
          (.inr (.inl ⟨rk₀, t₀, rfl⟩)) (.inr (.inl ⟨rk', t, rfl⟩)) (ht ▸ hk ▸ hcks)
        obtain ⟨hrk', _, hdhs_rand⟩ := createChain_snd_litJunk_tr hj hb
        exact hno_cks p st i rk' pk' hst hr (ht.trans hdhs_rand) hrk')
    (fun _ _ hok => lks_chainOK_createChain_known hj hok) n h

private theorem lks_freshSeed_alice {tr₀ : ExecTrace} (hCk : CkKnownCasesTRP)
    (hreach : ReachableTrace tr₀) (hI : SInvTR tr₀) (hD : CompDhsOriginInv tr₀)
    {ikA ikB pk pqpk e : DY.Bytes} {opk : Option DY.Bytes} {t₀ : Nat} (hj : LitJunk pk) (n : Nat)
    (h : (kdfCk (chainKeyAt (aliceAgreement ikA (randTerm t₀ 32) ikB pk pqpk opk e).2.ck n)).2.AttackerKnows tr₀) :
    (aliceAgreement ikA (randTerm t₀ 32) ikB pk pqpk opk e).2.ck.AttackerKnows tr₀ :=
  lks_freshSeed_of_chainBase hCk hreach hI (fun p st i hst _ hcks => by
      rcases hI.cks p st i hst with ⟨i', n', k, hk⟩ | ⟨rk', pk', k, hk, _⟩
      · obtain ⟨_, hb_eq⟩ := chainKeyAt_base_inj_tr (pk' := pk)
          (.inr (.inr ⟨ikA, ikB, pqpk, opk, t₀, e, rfl⟩)) (.inl ⟨i', n', rfl⟩) (hk ▸ hcks)
        exact lks_randTerm_ne_pqxdhKdf_ck i' n' _ hb_eq
      · obtain ⟨t, ht⟩ := lks_stored_dhs_rand hD hst
        obtain ⟨_, hb_eq⟩ := chainKeyAt_base_inj_tr
          (.inr (.inr ⟨ikA, ikB, pqpk, opk, t₀, e, rfl⟩)) (.inr (.inl ⟨rk', t, rfl⟩)) (ht ▸ hk ▸ hcks)
        exact pqxdhKdf_ck_ne_createChain_snd _ rk' pk' (randTerm t 32) hb_eq.symm)
    (fun _ _ hok => lks_chainOK_alice_known hj hok) n h

private theorem lks_spk_ne_dhs {tr : ExecTrace} (hreach : ReachableTrace tr)
    {b : Participant} {spkSk : DY.Bytes} {idx : Nat}
    (hspk : PQXDHStoredAt tr b { kind := .signedPrekey, sk := spkSk } idx) :
    ∃ t_spk, spkSk = randTerm t_spk 32 ∧ ∀ p st i, TRStateStoredAt p st i tr → st.dhs ≠ randTerm t_spk 32 := by
  have hInv := CompInv.spqrInv_of_reachable tr hreach
  obtain ⟨t_spk, hspk_eq, _, hr64, _⟩ := hInv.stOK b { kind := .signedPrekey, sk := spkSk } idx hspk
  refine ⟨t_spk, hspk_eq, fun p st i hst hdhs => ?_⟩
  obtain ⟨_, _, _, _, _, hrat, _⟩ := hInv.trStOK p st i hst
  rcases hrat with ⟨t', ht', _, _, _, _, _, _, _, _, _, _, _, _, _, hn3, _, _⟩ | ⟨t', _, ht', _, hn⟩
  · have ht := (CompInv.rnd_inj (hdhs.symm.trans ht')).1
    have hidx : t' + 3 = t_spk + 1 := by omega
    rw [hidx] at hn3; exact CompInv.HsClassHelpers.randAt_not_netAt hr64 hn3
  · have ht := (CompInv.rnd_inj (hdhs.symm.trans ht')).1
    subst ht; exact CompInv.HsClassHelpers.randAt_not_netAt hr64 hn

/-! ## `SInvTR` frame steps and reachability -/

private abbrev RecvEntryOK (tr : ExecTrace) (c : RecvChain) : Prop :=
  ChainOKTR tr c.ratchetKey c.chainKey ∨ ∃ ikA ikB pqpk opk t e,
    c.chainKey = (aliceAgreement ikA (randTerm t 32) ikB c.ratchetKey pqpk opk e).2.ck

private theorem RecvEntryOK.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {c : RecvChain}
    (h : RecvEntryOK tr c) : RecvEntryOK tr' c :=
  h.imp (fun hok => hok.mono hle) id

private theorem sinv_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (h : SInvTR tr)
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl) :
    SInvTR (tr.append e) where
  recv p st i hst c hc :=
    RecvEntryOK.mono (Trace.append_le tr e) (h.recv p st i (trStateStoredAt_append_other hnone_st hst) c hc)
  skip s pk n seed rIdx src j hev := by
    obtain ⟨ck, h1, h2⟩ := h.skip s pk n seed rIdx src j (eventLoggedAt_append_other hnone_tr hev)
    exact ⟨ck, h1, h2.mono (Trace.append_le tr e)⟩
  cks p st i hst := h.cks p st i (trStateStoredAt_append_other hnone_st hst)

private theorem sinv_append_tr {tr : ExecTrace} {ev : TREvent}
    (hev : ∀ s pk n seed rIdx src, ev ≠ TREvent.SkippedKeyStored s pk n seed rIdx src)
    (h : SInvTR tr) : SInvTR (tr.append (TREvE ev)) where
  recv p st i hst c hc :=
    RecvEntryOK.mono (Trace.append_le tr _) (h.recv p st i (trStateStoredAt_append_other rfl hst) c hc)
  skip s pk n seed rIdx src j hl := by
    rcases eventLoggedAt_append_same hl with ⟨_, hl⟩ | ⟨_, heq⟩
    · obtain ⟨ck, h1, h2⟩ := h.skip s pk n seed rIdx src j hl
      exact ⟨ck, h1, h2.mono (Trace.append_le tr _)⟩
    · exact absurd heq (hev s pk n seed rIdx src)
  cks p st i hst := h.cks p st i (trStateStoredAt_append_other rfl hst)

private theorem sinv_append_st {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hrecv : ∀ c ∈ st₀.recv, RecvEntryOK tr c) (hcks : CksOKTR st₀) (h : SInvTR tr) :
    SInvTR (tr.append (TRStE p₀ st₀)) where
  recv p st i hst c hc := by
    rcases trStateStoredAt_append_same hst with ⟨_, hst⟩ | ⟨_, _, rfl⟩
    · exact RecvEntryOK.mono (Trace.append_le tr _) (h.recv p st i hst c hc)
    · exact RecvEntryOK.mono (Trace.append_le tr _) (hrecv c hc)
  skip s pk n seed rIdx src j hl := by
    obtain ⟨ck, h1, h2⟩ := h.skip s pk n seed rIdx src j (eventLoggedAt_append_other rfl hl)
    exact ⟨ck, h1, h2.mono (Trace.append_le tr _)⟩
  cks p st i hst := by
    rcases trStateStoredAt_append_same hst with ⟨_, hst⟩ | ⟨_, _, rfl⟩
    · exact h.cks p st i hst
    · exact hcks

private theorem sinv_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src k : Nat)
    (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace) (hck : ChainOKTR tr pk ck) (h : SInvTR tr) :
    SInvTR ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val := by
  induction k generalizing ck n tr with
  | zero => unfold logSkippedKeys; rw [Traceful.run_pure]; exact h
  | succ k ih =>
    unfold logSkippedKeys
    rw [Symbolic.Swarm.COMPOSED.CompPresTRExp.run_logEvent_bind_snd (Ev := TREvent)]
    refine ih (kdfCk ck).1 (n + 1) _ ((lks_chainOK_kdfCk_fst hck).mono (Trace.append_le tr _))
      { recv := fun p st i hst c0 hc0 =>
          RecvEntryOK.mono (Trace.append_le tr _) (h.recv p st i (trStateStoredAt_append_other rfl hst) c0 hc0)
        skip := fun s0 pk0 n0 seed0 rIdx0 src0 j hl => by
          rcases eventLoggedAt_append_same hl with ⟨_, hl⟩ | ⟨_, heq⟩
          · obtain ⟨ck0, h1, h2⟩ := h.skip s0 pk0 n0 seed0 rIdx0 src0 j hl
            exact ⟨ck0, h1, h2.mono (Trace.append_le tr _)⟩
          · injection heq with _ hpk _ hseed; subst hpk hseed
            exact ⟨ck, rfl, hck.mono (Trace.append_le tr _)⟩
        cks := fun p st i hst => h.cks p st i (trStateStoredAt_append_other rfl hst) }

private theorem cksOK_kdfCk {st : TRState} {spqr' : _} (hcks : CksOKTR st) :
    CksOKTR { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := spqr' } := by
  rcases hcks with ⟨i, n, k, hck⟩ | ⟨rk, pk, k, hck, hrk⟩
  · exact .inl ⟨i, n, k + 1, by dsimp only; rw [hck, chainKeyAt_succ_eq_kdfCk_fst]⟩
  · exact .inr ⟨rk, pk, k + 1, by dsimp only; rw [hck, chainKeyAt_succ_eq_kdfCk_fst], hrk⟩

/-- Every reachable composed trace satisfies `SInvTR`. -/
theorem sinvTR_reachable (hCk : CkKnownCasesTRP) {tr : ExecTrace} (hreach : ReachableTrace tr) :
    SInvTR tr :=
  reachability_of_steps SInvTR
    ⟨fun _ _ _ h => by simp [TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ _ _ _ _ h => by simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ h => by simp [TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h⟩
    (fun _ _ h => sinv_append_other h) (fun _ _ h => sinv_append_other h)
    (fun _ _ h => sinv_append_other h) (fun _ _ _ h => sinv_append_other h)
    (fun _ _ _ hne h => sinv_append_tr hne h)
    (fun a b idH regB bh t _ hJ => preserves_aliceStart_at a b idH regB bh hJ (sinv_append_other hJ)
      fun ikA ikB _ spk pqpk opk _ _ _ _ _ _ _ _ =>
        sinv_append_st (fun c hc => by
            dsimp only [aliceInitSt] at hc; rw [List.mem_singleton] at hc; subst hc
            exact .inr ⟨ikA, ikB, pqpk, opk, t.length, randTerm (t.length + 1) 32, rfl⟩)
          (.inr ⟨_, _, 0, rfl, rfl⟩)
          (sinv_append_other (sinv_append_tr (by intros; rintro ⟨⟩)
            (sinv_append_other (sinv_append_other (sinv_append_other
              (sinv_append_other (sinv_append_other (sinv_append_other hJ)))))))))
    (fun b a kh regA mh pq sp t hR hJ => preserves_bobStart_at b a kh regA mh pq sp hJ
      (sinv_append_other ·) (fun _ _ _ _ _ h => sinv_append_other h)
      (fun _ _ h => sinv_append_other h) (fun _ _ hne h => sinv_append_tr hne h)
      (fun _ _ h => sinv_append_other h)
      fun sB sS sQ o ikA ek ct keys raw msg seed c' spqr' _ pqSalt m tr_pre
        hspk _ hraw_ak hparse hCons _ hmac _ _ _ _ hle04 hle47 _ hJ4 => by
        obtain ⟨t_spk, hspk_eq, hne_dhs⟩ := lks_spk_ne_dhs hR hspk
        obtain ⟨hseed, hc'k, hc'r⟩ := lks_consumeMessageKey_eq hCons
        have hgood : GoodTR t msg.ratchetKey (createChain keys.rk msg.ratchetKey sS).2 := by
          intro hj
          have hpk_ak := lks_ratchetKey_known_of_parse hraw_ak hparse
          have hseed' : seed = (kdfCk (chainKeyAt (createChain keys.rk msg.ratchetKey
              (randTerm t_spk 32)).2 (msg.counter.toNat - 0))).2 := by
            dsimp [CompInv.CompPresBob.bobRatchetedChain] at hseed; rw [← hspk_eq]; exact hseed
          rw [hseed'] at hmac
          have hseed_ak := seed_known_of_forgedMac_tr hR hraw_ak hparse hmac hj
          rw [hspk_eq]
          exact ⟨hpk_ak, lks_freshSeed_createChain hCk hR hJ (compDhsOriginInv_reachable hR) hj
            (fun p st i _ _ hst _ hdhs _ => hne_dhs p st i hst hdhs) _ hseed_ak⟩
        have hc0 : ChainOKTR t msg.ratchetKey
            (CompInv.CompPresBob.bobRatchetedChain keys msg.ratchetKey sS).chainKey :=
          ⟨_, 0, rfl, hgood, .inr (.inl ⟨keys.rk, t_spk, by dsimp [CompInv.CompPresBob.bobRatchetedChain]; rw [hspk_eq]⟩)⟩
        have hc'0 : ChainOKTR t c'.ratchetKey c'.chainKey := by
          rw [hc'k, hc'r]
          obtain ⟨b, k, hck, hg, hb⟩ := hc0
          exact lks_chainOK_kdfCk_fst ⟨b, k + _, by rw [hck, chainKeyAt_add], hg, hb⟩
        have hc4 := hc0.mono hle04
        have hc'4 := hc'0.mono hle04
        refine ⟨sinv_logSkippedKeys _ _ _ _ _ _ _ _ hc4 hJ4, fun hJ7 =>
          sinv_append_st (fun x hx => by
            rcases lks_mem_setRecvChain hx with rfl | hx
            · exact .inl (hc'4.mono hle47)
            · dsimp [CompInv.CompPresBob.bobRatchetedSt] at hx
              rw [List.mem_singleton] at hx; subst hx; exact .inl (hc4.mono hle47))
            (.inr ⟨_, msg.ratchetKey, 0, rfl, rfl⟩) hJ7⟩)
    (fun me stH coins pq t _ _ hJ => preserves_messageEncrypt_at me stH coins pq hJ
      (fun _ _ h => sinv_append_other h) (fun _ _ _ h => sinv_append_other h)
      (fun _ _ hne h => sinv_append_tr hne h)
      fun st _ hst _ hle03 hle35 hJ5 => sinv_append_other (sinv_append_st
        (fun c hc => RecvEntryOK.mono (Trace.le_trans _ _ _ hle03 hle35) (hJ.recv me st stH hst c hc))
        (cksOK_kdfCk (hJ.cks me st stH hst)) hJ5))
    (fun me stH msgH pq sp t hR _ hJ => preserves_messageDecrypt_at me stH msgH pq sp hJ
      (sinv_append_other ·) (fun _ _ _ _ _ _ h => sinv_append_other h)
      (fun _ _ hne h => sinv_append_tr hne h)
      fun st0 st c c' raw msg seed _ _ _ _ _ tr_t hst0 hraw_ak hparse hspec hCons _ hmac
        hle_t _ _ hle_t7 _ hJt => by
        have hD := compDhsOriginInv_reachable hR
        have hDep := depthTR_reachable hR
        obtain ⟨hseed, hc'k, hc'r⟩ := lks_consumeMessageKey_eq hCons
        have ⟨hc0, hrecv_t, hcks⟩ :
            ChainOKTR t msg.ratchetKey c.chainKey ∧
            (∀ x ∈ st.recv, RecvEntryOK tr_t x) ∧ CksOKTR st := by
          rcases hspec with ⟨_, rfl, hfind⟩ | ⟨_, rfl, rfl⟩
          · have hcmem : c ∈ st.recv := List.mem_of_find?_eq_some hfind
            have hck : c.ratchetKey = msg.ratchetKey := by
              simpa [findRecvChain] using List.find?_some hfind
            have hc0 : ChainOKTR t msg.ratchetKey c.chainKey := by
              rcases hJ.recv me st stH hst0 c hcmem with hc_ok | ⟨ikA, ikB, pqpk, opk, t₀, e, hck_eq⟩
              · rw [← hck]; exact hc_ok
              · rw [hck] at hck_eq
                refine ⟨c.chainKey, 0, rfl, fun hj => ?_, .inr (.inr ⟨ikA, ikB, pqpk, opk, t₀, e, hck_eq⟩)⟩
                have hpk_ak := lks_ratchetKey_known_of_parse hraw_ak hparse
                rw [hseed, hck_eq] at hmac
                have hseed_ak := seed_known_of_forgedMac_tr hR hraw_ak hparse hmac hj
                rw [hck_eq]; exact ⟨hpk_ak, lks_freshSeed_alice hCk hR hJ hD hj _ hseed_ak⟩
            exact ⟨hc0, fun x hx => RecvEntryOK.mono hle_t (hJ.recv me st stH hst0 x hx),
              hJ.cks me st stH hst0⟩
          · obtain ⟨t₀, ht₀⟩ := lks_stored_dhs_rand hD hst0
            have hgood : GoodTR t msg.ratchetKey (createChain st0.rk msg.ratchetKey st0.dhs).2 := by
              intro hj
              have hpk_ak := lks_ratchetKey_known_of_parse hraw_ak hparse
              have hseed' : seed = (kdfCk (chainKeyAt (createChain st0.rk msg.ratchetKey
                  (randTerm t₀ 32)).2 (msg.counter.toNat - 0))).2 := by
                dsimp [dhRatchetNextChain] at hseed; rw [← ht₀]; exact hseed
              rw [hseed'] at hmac
              have hseed_ak := seed_known_of_forgedMac_tr hR hraw_ak hparse hmac hj
              rw [ht₀]
              exact ⟨hpk_ak, lks_freshSeed_createChain hCk hR hJ hD hj
                (fun p st1 i rk' pk' hst1 hr hdhs hrk' => by
                  have hsd : saltDepth st1.rk = saltDepth st0.rk + 2 := by
                    rw [hr, saltDepth_createChain_fst, hrk']
                  have d1 := hDep p st1 i hst1
                  have d0 := hDep me st0 stH hst0
                  have hdhs_eq : st1.dhs = st0.dhs := hdhs.trans ht₀.symm
                  have hu := hD.dhs_unique st1.dhs (st1.sessionInfo p) st1.rIdx
                    (st0.sessionInfo me) st0.rIdx
                    (.inl ⟨st1, i, hst1, rfl, rfl, rfl⟩)
                    (.inl ⟨st0, stH, hst0, rfl, hdhs_eq.symm, rfl⟩)
                  omega) _ hseed_ak⟩
            have hc0 : ChainOKTR t msg.ratchetKey (dhRatchetNextChain st0 msg.ratchetKey).chainKey :=
              ⟨_, 0, rfl, hgood, .inr (.inl ⟨st0.rk, t₀, by dsimp [dhRatchetNextChain]; rw [ht₀]⟩)⟩
            refine ⟨hc0, fun x hx => ?_, .inr ⟨_, msg.ratchetKey, 0, rfl, rfl⟩⟩
            rcases List.mem_append.mp (List.mem_of_mem_drop hx) with hx0 | hxc
            · exact RecvEntryOK.mono hle_t (hJ.recv me st0 stH hst0 x hx0)
            · rw [List.mem_singleton] at hxc; subst hxc; exact .inl (hc0.mono hle_t)
        have hc_t := hc0.mono hle_t
        have hck_eq : c.ratchetKey = msg.ratchetKey := by
          rcases hspec with ⟨_, _, hfind⟩ | ⟨_, _, rfl⟩
          · simpa [findRecvChain] using List.find?_some hfind
          · rfl
        have hc'_t : ChainOKTR tr_t c'.ratchetKey c'.chainKey := by
          rw [hc'k, hc'r, hck_eq]
          obtain ⟨b, k, hck, hg, hb⟩ := hc_t
          exact lks_chainOK_kdfCk_fst ⟨b, k + _, by rw [hck, chainKeyAt_add], hg, hb⟩
        refine ⟨sinv_logSkippedKeys _ _ _ _ _ _ _ _ hc_t hJt, fun hJ7 =>
          sinv_append_st (fun x hx => by
            rcases lks_mem_setRecvChain hx with rfl | hx
            · exact .inl (hc'_t.mono hle_t7)
            · exact RecvEntryOK.mono hle_t7 (hrecv_t x hx)) hcks hJ7⟩)
    (fun me stH msgH evH pq sp t _ _ hJ => preserves_messageDecryptSkipped_at me stH msgH evH pq sp hJ
      (fun _ _ _ _ _ h => sinv_append_other h) (fun _ _ hne h => sinv_append_tr hne h)
      fun st _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hle04 hJ4 =>
        sinv_append_st (fun c hc => RecvEntryOK.mono hle04 (hJ.recv me st stH hst c hc))
          (hJ.cks me st stH hst) hJ4)
    hreach

/-! ## Chain-key safety (`ckKnownCasesTR`) and `LitJunk` skipped-seed knowledge -/

private def KdfOKTR (T : ExecTrace) (s i : DY.Bytes) : Prop :=
  (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  (i = litByte 0x01 ∧ ∃ j ses pk n rIdx src,
    T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s i) rIdx src) j) ∨
  (i = litByte 0x02 ∧ StoredCkTR T (KdfExtract.kdfExtract s i)) ∨
  i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∨
  ∃ b1, IsRatchetOrPqxdhBlock23 b1 i

private abbrev safeCkTRSpec : SafeSpec where
  PKdf := KdfOKTR
  PTrunc := TruncInputValidTR
  kdf_mono hle h := by
    rcases h with ⟨hs, hi⟩ | ⟨h01, j, ses, pk, n, rIdx, src, hev⟩ | ⟨h02, p, st, k, hat, hx⟩ | h | h
    · exact .inl ⟨DY.Bytes.AttackerKnows_le _ _ _ hle hs, DY.Bytes.AttackerKnows_le _ _ _ hle hi⟩
    · exact .inr (.inl ⟨h01, j, ses, pk, n, rIdx, src, CompInv.evAt_mono hle hev⟩)
    · exact .inr (.inr (.inl ⟨h02, p, st, k, CompTrace.at?_le_some hle hat, hx⟩))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  trunc_mono hle h := h.mono hle
  kdf_ak hs hi := .inl ⟨hs, hi⟩
  trunc_ak hm := .inl hm

private theorem ckReachSpec : SafeReachSpec safeCkTRSpec :=
  SafeReachSpec.ofKdfRules
    (fun _ _ => .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inr rfl)⟩)))))
    (fun _ _ => .kdfExtract (.inr (.inr (.inr (.inl rfl)))))
    (fun _ _ => .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inl rfl⟩)))))
    (fun _ _ => .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inl rfl)⟩)))))
    (fun hst hck => .kdfExtract (.inr (.inr (.inl ⟨rfl, _, _, _, hst, hck⟩))))
    (fun hev => .kdfExtract (.inr (.inl ⟨rfl, _, _, _, _, _, _, hev⟩)))
    (fun _ _ _ _ _ _ _ hwire hmac _ => by
      rw [hmac, hwire]; exact .trunc8 (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))

/-- On a reachable composed trace, an attacker-known next chain key `(kdfCk ck).1` either comes
from an attacker-known `ck` or is stored on `T`. -/
theorem ckKnownCasesTR : CkKnownCasesTRP := by
  intro T hreach ck hak
  rcases (safeTerm_kdfExtract_iff (S := safeCkTRSpec) ck (litByte 0x02)).mp
      (safeTerm_of_attackerKnows_reachable ckReachSpec hreach hak) with
    ⟨hck, _⟩ | ⟨h1, _⟩ | ⟨_, hst⟩ | hwr1 | ⟨_, hwr2⟩
  · exact .inl hck
  · exact absurd (CompTermAlgebra.litByte_inj h1) (by decide)
  · exact .inr hst
  · exact absurd hwr1.symm (concat_ne_literal _ _ _)
  · exact (IsRatchetOrPqxdhBlock23.ne_literal hwr2).elim

/-- On a reachable trace, a logged skipped seed on a `LitJunk` ratchet key is attacker-known,
as is the ratchet key. -/
theorem skippedSeedKnownTR_of_litJunk {tr : ExecTrace} (hreach : ReachableTrace tr)
    {evIdx : Nat} {ses : SessionInfo} {pk : DY.Bytes} {n : UInt32} {seed : DY.Bytes}
    {rIdx src : Nat}
    (hlog : tr.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx src) evIdx)
    (hj : LitJunk pk) :
    pk.AttackerKnows tr ∧ seed.AttackerKnows tr :=
  skippedSeedKnownTR_of_sinv (sinvTR_reachable ckKnownCasesTR hreach) hlog hj

end SInvReach

end Symbolic.Swarm.CREF.TR.G1

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain messageVersion x25519LowOrder createChain
  kdfRk hkdfBlock1 hkdfBlock2 hmac)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.TripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.TR.G1
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)

local notation "SpqrSem" => OpaqueSymbolSemantics

unseal DY.Bytes in
private instance subDhSVL (i : ExternInterpretation) (S : SpqrSem) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeDh i) (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, dhFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩
unseal DY.Bytes in
private instance subKdf0SVL (i : ExternInterpretation) (S : SpqrSem) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeKdf i) (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, kdfFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩
unseal DY.Bytes in
private instance subVariant0SVL (i : ExternInterpretation) (S : SpqrSem) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeVariant i) (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, x25519Funs, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

namespace RecvDecStep.SkippedVarLit

private theorem gamma_x25519Variant_raw (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (k : DY.Bytes) (v : Fin 4) (t : Fin 8) :
    gamma i S g (({ key := k, variation := v, torsion := t } : DY.X25519.Variant.SubF DY.Bytes).pack) =
      DY.Libsignal.Refinement.variantBytes
        (DY.Libsignal.Refinement.torsionShift i (gamma i S g k) t) v := by
  unfold gamma gamma'; rw [DY.Bytes.rec_eq (concretizeVariant i) (concretizeAll i S g)]; rfl

private theorem torsionShift_length (i : ExternInterpretation) (p : HwBytes) (t : Fin 8) :
    (DY.Libsignal.Refinement.torsionShift i p t).length = p.length := by
  unfold DY.Libsignal.Refinement.torsionShift
  split
  · rfl
  · rename_i h; have hlen : p.length = 32 := by revert h; simp
    split
    · split
      · rename_i q _ hq; omega
      · rfl
    · rfl

private theorem agreement_gamma_x25519Key (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (hEq : ExternCryptoLawsHold i) (a : HwBytes) (pk : DY.Bytes) :
    i DY.Libsignal.Refinement.x25519AgreementSymbol
        [a, gamma i S g (DY.X25519.normalizeX25519Key pk)] =
      i DY.Libsignal.Refinement.x25519AgreementSymbol [a, gamma i S g pk] := by
  unfold DY.X25519.normalizeX25519Key
  split
  · rename_i x h; have hv := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
    simp only [h] at hv; rw [← hv, gamma_x25519Variant_raw]
    by_cases hl : (gamma i S g x.key).length = 32
    · have hl' := (torsionShift_length i (gamma i S g x.key) x.torsion).trans hl
      have hs := DY.Libsignal.Refinement.variantBytes_spec _ hl' x.variation
      rw [← hEq.x25519_agreement_torsion_invariant a (gamma i S g x.key) x.torsion]
      exact hEq.x25519_agreement_reads_u_coordinate a _ _ hl' hs.1 hs.2.symm
    · unfold DY.Libsignal.Refinement.torsionShift DY.Libsignal.Refinement.variantBytes
      simp [hl]
  · rfl

private theorem dh_pack_exists (pk sk : DY.Bytes) :
    ∃ p s, DY.DiffieHellman.dh pk sk = ({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  rcases pk.view? DY.DiffieHellman.DhPk.SubF with _ | p
  · exact ⟨pk, sk, rfl⟩
  · dsimp only; split <;> exact ⟨_, _, rfl⟩

private theorem shape_dh_pack (i : ExternInterpretation) (S : SpqrSem) (g : Ghost) (pk sk : DY.Bytes) :
    (gamma' i S g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape =
      ({ pk := (gamma' i S g pk).shape, sk := (gamma' i S g sk).shape } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  unfold gamma'; rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; rfl

private theorem mem_memo_dh (i : ExternInterpretation) (S : SpqrSem) (g : Ghost) (pk sk : DY.Bytes) :
    let d := DY.DiffieHellman.dh pk sk
    (d, (gamma' i S g d).shape, gamma i S g d) ∈ (gamma' i S g d).memo := by
  intro d; dsimp only [d]; obtain ⟨p, s, heq⟩ := dh_pack_exists pk sk; rw [heq]
  unfold gamma gamma'; rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]
  exact List.Mem.head _

private theorem mem_memo_kdfExtract (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (salt ikm : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes}
    (h : e ∈ (gamma' i S g salt).memo ∨ e ∈ (gamma' i S g ikm).memo) :
    e ∈ (gamma' i S g (DY.KdfExtract.kdfExtract salt ikm)).memo := by
  unfold gamma' at h ⊢
  rw [show DY.KdfExtract.kdfExtract salt ikm =
      ({ salt := salt, ikm := ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g)]
  simp only [concretizeKdf, node, List.mem_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append]
  exact Or.inr h

/-- If `gamma i S g L = gamma i S g pk` and `gamma i S g pk` is not a low-order point, then
`x25519LowOrder L = false`. -/
theorem x25519LowOrder_false_of_gamma_eq_notLow
    (i : ExternInterpretation) (S : SpqrSem) (g : Ghost) (hEq : ExternCryptoLawsHold i)
    {L pk : DY.Bytes} (hγ : gamma i S g L = gamma i S g pk)
    (hNotLow : DY.X25519.isLowOrderKey ((gamma i S g pk).map BitVec.toNat) = false) :
    x25519LowOrder L = false := by
  unfold x25519LowOrder
  rcases hb : DY.Literal.bytesToLiteral (DY.X25519.normalizeX25519Key L) with _ | b
  · rfl
  · dsimp only
    have hlit : DY.X25519.normalizeX25519Key L = DY.Literal.literalToBytes b := by
      have := DY.Literal.literalToBytes_bytesToLiteral (DY.X25519.normalizeX25519Key L); rwa [hb] at this
    have hlow_eq : DY.X25519.isLowOrderKey ((gamma i S g (DY.X25519.normalizeX25519Key L)).map BitVec.toNat) =
        DY.X25519.isLowOrderKey ((gamma i S g L).map BitVec.toNat) := by
      unfold DY.X25519.normalizeX25519Key
      split
      · rename_i x h; have hv := DY.Bytes.pack_view? DY.X25519.Variant.SubF L
        simp only [h] at hv; rw [← hv, gamma_x25519Variant_raw]
        by_cases hl : (gamma i S g x.key).length = 32
        · have hlp := (torsionShift_length i (gamma i S g x.key) x.torsion).trans hl
          have hs := DY.Libsignal.Refinement.variantBytes_spec _ hlp x.variation
          have h1 := hEq.x25519_agreement_zero_iff_low_order (List.replicate 32 0) _ (by simp) hlp
          have h2 := hEq.x25519_agreement_zero_iff_low_order (List.replicate 32 0) _ (by simp) hl
          rw [hEq.x25519_agreement_torsion_invariant] at h1
          have hts := Bool.eq_iff_iff.mpr (h1.symm.trans h2)
          have hu : DY.X25519.uCoord ((DY.Libsignal.Refinement.torsionShift i
                (gamma i S g x.key) x.torsion).map BitVec.toNat) =
              DY.X25519.uCoord ((DY.Libsignal.Refinement.variantBytes
                (DY.Libsignal.Refinement.torsionShift i (gamma i S g x.key) x.torsion)
                x.variation).map BitVec.toNat) := hs.2.symm
          rw [← hts]; unfold DY.X25519.isLowOrderKey
          rw [List.length_map, List.length_map, hs.1, hlp, hu]
        · unfold DY.Libsignal.Refinement.torsionShift DY.Libsignal.Refinement.variantBytes
          simp [hl]
      · rfl
    rw [hlit, gamma_lit, hγ, hNotLow] at hlow_eq
    have hm : (ofByteArray b).map BitVec.toNat = b.data.toList.map UInt8.toNat := by
      unfold ofByteArray; rw [List.map_map]; rfl
    rwa [hm] at hlow_eq

private theorem dh_dhPk_pack_cases (a sk : DY.Bytes) :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) sk =
      ({ pk := DY.DiffieHellman.dhPk a, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack ∨
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) sk =
      ({ pk := DY.DiffieHellman.dhPk sk, sk := a } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  rw [DY.BytesView.view_pack (SubF := DY.DiffieHellman.DhPk.SubF)]; dsimp only; split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem dh_pack_inj {p s p' s' : DY.Bytes}
    (h : ({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack =
      ({ pk := p', sk := s' } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) : p = p' ∧ s = s' := by
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.DiffieHellman.Dh.SubF) h
  rw [DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF),
      DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF)] at hv
  injection hv with hmk; injection hmk with h1 h2; exact ⟨h1, h2⟩

private theorem shape_eq_of_shape_dh_eq (i : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    {K a sk : DY.Bytes} (hsh : (gamma' i S g (DY.DiffieHellman.dh K sk)).shape =
      (gamma' i S g (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) sk)).shape) :
    (gamma' i S g K).shape = (gamma' i S g (DY.DiffieHellman.dhPk a)).shape := by
  rw [G1.shape_dhPk_tr]
  cases hK : K.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    have hpack : DY.DiffieHellman.dh K sk = ({ pk := K, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
      dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]; rw [hK]
    rw [hpack, shape_dh_pack] at hsh
    rcases dh_dhPk_pack_cases a sk with h2 | h2 <;>
      rw [h2, shape_dh_pack, G1.shape_dhPk_tr] at hsh <;> obtain ⟨e1, e2⟩ := dh_pack_inj hsh
    · exact e1
    · rw [e1, e2]
  | some p =>
    have hKp : K = DY.DiffieHellman.dhPk p.sk := by
      have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF K
      simp only [hK] at hv; exact hv.symm
    subst hKp
    rw [G1.shape_dhPk_tr]; congr 1
    rcases dh_dhPk_pack_cases p.sk sk with h1 | h1 <;>
      rcases dh_dhPk_pack_cases a sk with h2 | h2 <;>
      simp only [h1, h2, shape_dh_pack, G1.shape_dhPk_tr] at hsh <;> obtain ⟨e1, e2⟩ := dh_pack_inj hsh
    · exact G1.lkk_dhPk_inj e1
    · exact (G1.lkk_dhPk_inj e1).trans e2
    · exact e2.trans (G1.lkk_dhPk_inj e1)
    · exact e2

unseal DY.Bytes in
private theorem dh_not_mem_ptAtoms (r₀ : ProtocolSetup) (ms : List Move) (x y : DY.Bytes) :
    DY.DiffieHellman.dh x y ∉ plaintextTerms (runVis r₀ ms) ++ [] := fun hp => by
  obtain ⟨p, s, heq⟩ := dh_pack_exists x y; rw [heq, List.append_nil] at hp
  exact not_mem_ptAtoms_of_view_random_isNone r₀ ms [] (fun _ h => nomatch h)
    (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)
    (by rw [DY.BytesView.view?_pack_eq_none DY.Random.Random]; rfl) (by rwa [List.append_nil])

/-- Rules out a non-colliding wire representation whose ratchet key matches the bytes of an
installed `CaseA'` non-low-order ratchet key `pk` while differing in normalized X25519 base. -/
theorem false_of_skippedVar_diffBase
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g' : Ghost) (ms₁ : List Move) (body : HwBytes)
    (m : SignalMessage) (st₁_post : TRState) (c₁ : RecvChain) (t₀ pk : DY.Bytes)
    (msg₀ : TRSignalMsg) (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hNotCol : ¬RecvCollision interpretation r₀ S g' ms₁ t₀)
    (hst₁_post : st₁_post ∈ availableStates r₀ (runTraceMoves r₀ ms₁))
    (hc₁ : c₁ ∈ st₁_post.recv) (hcpk : c₁.ratchetKey = pk) (hCaseA' : CaseA' pk)
    (hrk_ne : msg₀.ratchetKey ≠ pk) (hHist : RecvHistInvTR interpretation S g' r₀ ms₁)
    (hIW : InstallWitnessTR r₀ (runTraceMoves r₀ ms₁))
    (hγ_pk : gamma interpretation S g' pk = m.senderRatchetKey.bytes.toList)
    (hbase : ¬DY.X25519.normalizeX25519Key msg₀.ratchetKey = DY.X25519.normalizeX25519Key pk)
    (hNotLow : DY.X25519.isLowOrderKey ((gamma interpretation S g' pk).map BitVec.toNat) = false) :
    False := by
  obtain ⟨a, ha⟩ := hCaseA'.2
  have hrig : ShapeRigid (DY.DiffieHellman.dhPk a) := ha ▸ hCaseA'.1
  have hγ0 : gamma interpretation S g' msg₀.ratchetKey = m.senderRatchetKey.bytes.toList :=
    ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1
  have hγ : gamma interpretation S g' msg₀.ratchetKey = gamma interpretation S g' c₁.ratchetKey := by
    rw [hγ0, hcpk, hγ_pk]
  have hlow := x25519LowOrder_false_of_gamma_eq_notLow interpretation S g' hEq (by rw [hγ0, hγ_pk]) hNotLow
  obtain ⟨H, hH, rk1, hHrk, c₂, h₂, hc₂⟩ := hIW st₁_post hst₁_post c₁ hc₁
  have hfind := findRecvChain_none_of_hist_tr hHist hH h₂ hc₂ (hcpk ▸ hrk_ne) hγ
  let d1 := DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg₀.ratchetKey) H.dhs
  let d2 := DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key c₁.ratchetKey) H.dhs
  let ckr := (createChain H.rk msg₀.ratchetKey H.dhs).2
  have hckr_wt := Symbolic.Swarm.CREF.Stage1Wire.createChain_snd_mem_whisperTrials_terms
    interpretation r₀ S g' (runTraceMoves r₀ ms₁) (honestSalts r₀ ms₁) H msg₀ hver₀ hH hfind hlow
  have hx1_memo : (d1, (gamma' interpretation S g' d1).shape, gamma interpretation S g' d1) ∈
      (gamma' interpretation S g' ckr).memo :=
    mem_memo_kdfExtract interpretation S g' _ _ (.inl (mem_memo_kdfExtract interpretation S g' _ _
      (.inr (mem_memo_dh interpretation S g' _ _))))
  have hx2_memo : (d2, (gamma' interpretation S g' d2).shape, gamma interpretation S g' d2) ∈
      (gamma' interpretation S g' ckr).memo := by
    refine mem_memo_kdfExtract interpretation S g' _ _ (.inl (mem_memo_kdfExtract interpretation S g' _ _ (.inl ?_)))
    rw [hHrk]
    exact mem_memo_kdfExtract interpretation S g' _ _ (.inl (mem_memo_kdfExtract interpretation S g' _ _
      (.inr (mem_memo_dh interpretation S g' _ _))))
  have hsh_ne : (gamma' interpretation S g' d1).shape ≠ (gamma' interpretation S g' d2).shape := fun hsh => by
    dsimp only [d1, d2] at hsh; rw [hcpk, ha] at hsh
    exact hbase ((eq_of_shape_eq_shapeRigid interpretation S g' hrig
      ((shape_eq_of_shape_dh_eq interpretation S g' hsh).trans (hrig.1 interpretation S g'))).trans ha.symm)
  have hγeq : gamma interpretation S g' d1 = gamma interpretation S g' d2 := by
    dsimp only [d1, d2]
    rw [gamma_dh interpretation hEq, gamma_dh interpretation hEq,
      agreement_gamma_x25519Key interpretation S g' hEq,
      agreement_gamma_x25519Key interpretation S g' hEq, hγ]
  have hinj : assumedInjective d1 = true := by
    obtain ⟨p, s, heq⟩ := dh_pack_exists (DY.X25519.normalizeX25519Key msg₀.ratchetKey) H.dhs
    dsimp only [d1]; rw [heq]; unfold assumedInjective
    rw [DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF)]; simp
  apply hNotCol
  refine Symbolic.Swarm.CREF.Stage1Wire.recvCollision_of_memoCollisionOn_sub (ns := [t₀, ckr]) hparse₀
    (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem t₀ hckr_wt)
    ⟨_, List.mem_flatMap.mpr ⟨ckr, by simp, hx1_memo⟩,
      _, List.mem_append_right _ (List.mem_flatMap.mpr ⟨ckr, by simp, hx2_memo⟩),
      hsh_ne, Or.inl hinj,
      fun h => False.elim (dh_not_mem_ptAtoms r₀ ms₁ (DY.X25519.normalizeX25519Key msg₀.ratchetKey) H.dhs h),
      fun h => False.elim (dh_not_mem_ptAtoms r₀ ms₁ (DY.X25519.normalizeX25519Key c₁.ratchetKey) H.dhs h),
      hγeq⟩

end RecvDecStep.SkippedVarLit

end Symbolic.Swarm.CREF.TR

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR (StE EvE NetE RndE Runs)
open Symbolic.Swarm.COMPOSED
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg consumeMessageKey)

private theorem tr_bobKeys_eq (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep) :
    TR.bobKeys r p x = bobKeys r p x := by
  unfold TR.bobKeys bobKeys Symbolic.Swarm.Stage1Trials.bobOpk? bobKeysOf
  rcases p.preKeyId with _ | id
  · rfl
  · by_cases h : (r.withOpk && id == r.opkId) = true <;>
      simp [h, Bind.bind, Option.bind, Pure.pure]

private theorem bobSaltSeed_unpack (r : ProtocolSetup) (p : PreKeyFields) (x : PreKeyRep)
    (msg : TRSignalMsg) (salt seed : DY.Bytes)
    (hparse : parseTrSignalMsg x.msg = some msg) (hss : TR.bobSaltSeed r p x = some (salt, seed)) :
    ∃ opk c' st', OpkSel r p opk ∧
      consumeMessageKey (bobChain r (bobKeysOf r x opk) msg) msg.counter = some (seed, c') ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobKeysOf r x opk).pqr TripleRatchet.spqrB2A)
        msg.pqRatchet (preKeySpqrIndex p) = some (st', salt) := by
  unfold TR.bobSaltSeed at hss
  have hbc : ∀ k, TR.bobChain r k msg = bobChain r k msg := fun _ => rfl
  rw [tr_bobKeys_eq] at hss
  rcases hbk : bobKeys r p x with _ | keys
  · simp [hbk, Bind.bind, Option.bind] at hss
  · obtain ⟨opk, hsel, rfl⟩ := bobKeys_unpack r p x keys hbk
    simp only [hbk, hparse, hbc, Bind.bind, Option.bind, Pure.pure] at hss
    rcases hcmk : consumeMessageKey (bobChain r (bobKeysOf r x opk) msg) msg.counter with _ | ⟨seed', c'⟩ <;>
      simp only [hcmk] at hss
    · cases hss
    · rcases hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobKeysOf r x opk).pqr TripleRatchet.spqrB2A)
          msg.pqRatchet (preKeySpqrIndex p) with _ | ⟨st', salt'⟩ <;> simp only [hspqr] at hss
      · cases hss
      · rcases Prod.mk.inj (Option.some.inj hss) with ⟨rfl, rfl⟩
        exact ⟨opk, c', st', hsel, hcmk, hspqr⟩

theorem version_eq_messageVersion_of_preKeyRepresentations
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {b : HwBytes} {p : PreKeyFields} {x : PreKeyRep} {msg : TRSignalMsg}
    (hp : parsePreKeyWire b = some p)
    (hver : p.inner.messageVersion = BitVec.ofNat 8 TripleRatchet.messageVersion.toNat)
    (hx : x ∈ preKeyRepresentations interpretation r S g ms b)
    (hparse : parseTrSignalMsg x.msg = some msg) :
    msg.version = TripleRatchet.messageVersion := by
  rcases hx with ⟨_, _, _, _, p₂, hp₂, msg₁, hparse₁, _, _, _, _, _, _, _, hver₁⟩
  cases hp.symm.trans hp₂
  cases hparse.symm.trans hparse₁
  exact UInt8.ext (by rw [hver₁, hver]; decide)

theorem bobAgreement_of_not_implicitReject (r : ProtocolSetup) (x : PreKeyRep)
    (opk : Option DY.Bytes) :
    PQXDH.bobAgreement (setupSecret r 1) (setupSecret r 2) (setupSecret r 4) opk
      (setupPublic r 0) x.ek x.ct = some (bobKeysOf r x opk) :=
  rfl

theorem bobAgreement_eq_some (r : ProtocolSetup) (x : PreKeyRep) (opk : Option DY.Bytes) :
    PQXDH.bobAgreement (setupSecret r 1) (setupSecret r 2) (setupSecret r 4) opk
      (setupPublic r 0) x.ek x.ct = some (bobKeysOf r x opk) :=
  rfl

theorem rpk_at?_some_of_le {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace}
    (hle : t ≤ T) {j : Nat} {x : E} (h : (t.at? j : Option E) = some x) :
    (T.at? j : Option E) = some x := by
  by_cases hj : j < t.length
  · rw [← h, at?_of_le hle hj]
  · simp [Trace.at?, hj] at h

private theorem rpk_runTrace_at?_19 (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (ms : List Move) :
    (runTraceMoves r ms).at? 19 = some (StE r.bob { kind := .pqPrekey, sk := setupSecret r 4 }) :=
  rpk_at?_some_of_le (setupTrace_le_runTrace r ms) (TR.setupTrace_state_entries r hne).2.2.2.1

private theorem rpk_runTrace_at?_1 (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (ms : List Move) :
    (runTraceMoves r ms).at? 1 = some (EvE (.IdentityRegistered r.alice (setupPublic r 0)
        (DY.Signature.vk (randTerm 0 32)) true)) := by
  rw [(TR.setupPublic_eq r hne).1, (TR.setupSecret_eq r hne).1]
  refine rpk_at?_some_of_le (setupTrace_le_runTrace r ms) ?_
  rw [TR.setupTrace_eq r hne]
  cases r.withOpk <;>
    (simp only [↓reduceIte, Bool.false_eq_true, TR.setupTr5, TR.setupTr4, TR.setupTr3,
      TR.setupTr2, TR.setupTr1]
     repeat (first
       | (rw [TR.at?_append_of_lt _ _ ?hlt]
          case hlt => simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])
       | exact TR.at?_append_eq _ _
           (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])))

@[expose] def bobKeyHandlesOf (opk : Option DY.Bytes) : PQXDH.BobKeyHandles :=
  ⟨9, 13, 19, opk.map (fun _ => 24)⟩

theorem rpk_setupPublic_8 (r : ProtocolSetup) (hne : r.alice ≠ r.bob) (hw : r.withOpk = true) :
    setupPublic r 8 = DY.DiffieHellman.dhPk (setupSecret r 6) :=
  TR.setupPublic_8_eq r hne hw

private theorem visStampsLt_recv_bobStart {interpretation : ExternInterpretation}
    {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {b : HwBytes} {p : PreKeyFields} {x : PreKeyRep} {opk : Option DY.Bytes}
    {ts : Nat} (hrun : ModelRun r ms) (hts : (runTraceMoves r ms).length ≤ ts)
    (hx : x ∈ preKeyRepresentations interpretation r S g ms b) (hsel : OpkSel r p opk) :
    TR.FreshSigma.VisStampsLt interpretation S g ts
      ⟨.recv, [x.ek, x.ct, x.msg] ++ (opk.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩ := by
  have htr := TR.FreshSigma.traceEntriesLt_of_reachable interpretation S g ts hrun.2.2.1.1 hts
  refine TR.FreshSigma.visStampsLt_of_terms rfl fun t ht => ?_
  dsimp only at ht
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact TR.FreshSigma.traceEntriesLt_knows htr hx.1
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact TR.FreshSigma.traceEntriesLt_knows htr hx.2.1
      · rcases List.mem_singleton.mp ht with rfl
        exact TR.FreshSigma.traceEntriesLt_knows htr hx.2.2.1
  · rcases hsel with ⟨_, rfl⟩ | ⟨hw, _, rfl⟩
    · cases ht
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at ht
      subst ht
      rw [← rpk_setupPublic_8 r hne hw]
      exact TR.FreshSigma.stampsLt_setupPublic hts htr 8

theorem rpk_bobStart_of_exactRep_pqSalt_at {interpretation : ExternInterpretation}
    {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms : List Move} {τ : List MachineEvent} {b d pt : HwBytes} {p : PreKeyFields}
    {x : PreKeyRep} {msg : TRSignalMsg} {salt seed pqSalt m : DY.Bytes}
    {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hlt_pre : ∀ i (mv : Move) promote, ms[i]? = some mv → mv.prekeyPath? = some promote →
      callCount (runVis r (ms.take i)) < (callStarts τ).length)
    (hwho : who[(callStarts τ).length]? = some r.bob)
    (hno_done : ∀ q, parsePreKeyWire b = some q →
      ¬ ∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms), ecKey (gamma interpretation S g ek) = q.baseKey.take 33)
    (hp : parsePreKeyWire b = some p)
    (hver : p.inner.messageVersion = BitVec.ofNat 8 TripleRatchet.messageVersion.toNat)
    (hx : x ∈ preKeyRepresentations interpretation r S g ms b) (hcan : PQXDH.isCanonicalKey x.ek = true)
    (hparse : parseTrSignalMsg x.msg = some msg) (hlow : TripleRatchet.x25519LowOrder msg.ratchetKey = false)
    (hss : TR.bobSaltSeed r p x = some (salt, seed))
    (hpqSalt : (((runTraceMoves r ms).append (RndE 32)).append (NetE salt)).at? pqIdx = some (NetE pqSalt))
    (hmac : msg.mac = TripleRatchet.computeMac (TripleRatchet.trMsgKeys pqSalt seed).macKey
      (PQXDH.serializedIk (setupPublic r 0)) (PQXDH.serializedIk (setupPublic r 2)) msg.wire)
    (hdec : PQXDH.errToOption (DY.SymEnc.symDec (TripleRatchet.trMsgKeys pqSalt seed).cipherKey
      (TripleRatchet.trMsgKeys pqSalt seed).iv msg.ciphertext) = some m)
    (hpt : gamma interpretation S g m = pt)
    (hopk_unused : r.withOpk = true → p.preKeyId = some r.opkId →
      PQXDH.opkUsedB (runTraceMoves r ms) r.bob (DY.DiffieHellman.dhPk (setupSecret r 6)) = false)
    (hek : (runTraceMoves r ms).at? mh.ek = some (NetE x.ek))
    (hct : (runTraceMoves r ms).at? mh.ct = some (NetE x.ct))
    (hmsg : (runTraceMoves r ms).at? mh.msg = some (NetE x.msg)) :
    ∃ opk, OpkSel r p opk ∧
      let tr := runTraceMoves r ms; let kh := bobKeyHandlesOf opk
      let mBob := Move.bobStart r.bob r.alice kh 1 mh pqIdx (preKeySpqrIndex p) 3
      let g' : Ghost := { g with σ := TR.FreshSigma.updateFreshAt g.σ tr.length 32 d }
      MatchedPrefix interpretation r S who g' (ms ++ [mBob]) (τ ++ [.recv b, .rng d, .accept pt]) := by
  obtain ⟨opk, c', spqr', hsel, hcmk, hspqr⟩ := bobSaltSeed_unpack r p x msg salt seed hparse hss
  refine ⟨opk, hsel, ?_⟩
  intro tr kh mBob g'
  have hopk_st : StOpt tr r.bob kh.opk opk :=
    hsel.elim (fun ⟨_, h⟩ => by subst h; trivial)
      fun ⟨hwith, _, h⟩ => by subst h; exact MacInv.runTrace_at?_24 r hne ms hwith
  have hmac_eq : msg.mac = TripleRatchet.computeMac (TripleRatchet.trMsgKeys pqSalt seed).macKey
      (bobRatchetedSt r.alice (DY.DiffieHellman.dhPk (setupSecret r 1)) (setupPublic r 0)
        (bobKeysOf r x opk) (setupSecret r 2) msg.ratchetKey (randTerm tr.length 32)).peerIk
      (bobRatchetedSt r.alice (DY.DiffieHellman.dhPk (setupSecret r 1)) (setupPublic r 0)
        (bobKeysOf r x opk) (setupSecret r 2) msg.ratchetKey (randTerm tr.length 32)).myIk
      msg.wire := by
    have hp2 : setupPublic r 2 = DY.DiffieHellman.dhPk (setupSecret r 1) := by
      rw [(TR.setupPublic_eq r hne).2.1, (TR.setupSecret_eq r hne).2.1]
    simpa only [bobRatchetedSt, ← hp2] using hmac
  have hused : ∀ o, opk = some o →
      PQXDH.opkUsedB ((tr.append (RndE 32)).append (NetE salt)) r.bob (DY.DiffieHellman.dhPk o) = false := by
    intro o ho
    rw [opkUsedB_append_rnd_net]
    rcases hsel with ⟨_, rfl⟩ | ⟨hw, hpk, rfl⟩
    · cases ho
    · cases Option.some.inj ho; exact hopk_unused hw hpk
  have hruns := Runs.bobStart (MacInv.runTrace_at?_9 r hne ms) (MacInv.runTrace_at?_13 r hne ms)
    (rpk_runTrace_at?_19 r hne ms) hopk_st (rpk_runTrace_at?_1 r hne ms) hek hct hcan
    (bobAgreement_of_not_implicitReject r x opk) hmsg hparse
    (version_eq_messageVersion_of_preKeyRepresentations hp hver hx hparse)
    hlow hcmk hspqr hpqSalt hmac_eq hdec hused
  have hnext : mBob.next tr = bobStartTr tr r.bob r.alice
      (bobOut (setupSecret r 1) (setupSecret r 2) (setupSecret r 4) opk (setupPublic r 0)
        x.ek x.ct (bobKeysOf r x opk)) msg c' spqr' salt seed pqSalt m :=
    (TR.Runs.bind hruns (TR.Runs.pure () _)).2
  have hopk_pk := bobOpkPk_eq tr r.bob kh opk hopk_st
  have hek_sent := rpk_getMessageSentAt_of_at? hek
  have hct_sent := rpk_getMessageSentAt_of_at? hct
  have hmsg_sent := rpk_getMessageSentAt_of_at? hmsg
  have hvis := vis_bobStart hnext hopk_pk hek_sent hct_sent hmsg_sent
  have htr_lt := TR.FreshSigma.traceEntriesLt_of_reachable interpretation S g tr.length
    hmp.2.1.2.2.1.1 (Nat.le_refl tr.length)
  have hmp' : MatchedPrefix interpretation r S who g' ms τ :=
    TR.FreshSigma.matchedPrefix_updateFreshAt hmp (Nat.le_refl tr.length) 32 d
  have hrun' : ModelRun r (ms ++ [mBob]) :=
    DY.Libsignal.Composed.Refinement.modelRun_snoc hmp'.2.1
      ⟨rfl, anchored_bobStart hnext hopk_pk hek_sent hct_sent hmsg_sent, rfl, trivial, trivial⟩
      (by rw [DY.Libsignal.Composed.Refinement.runTrace_snoc]; exact b5_bobStart_reachable hmp.2.1.2.2.1.1 _ _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ _ _ hl => nomatch hl)
  have hrole' : RoleFaithful r who (ms ++ [mBob]) :=
    DY.Libsignal.Composed.Refinement.roleFaithful_snoc_party hmp'.2.2.1 rfl
      (by rw [DY.Libsignal.Composed.Refinement.matchedPrefix_callCount_eq hmp']; exact hwho)
  have hpath' : PathFaithful interpretation r S g' (ms ++ [mBob]) (τ ++ [.recv b, .rng d, .accept pt]) := by
    have hcs_app : callStarts (τ ++ [.recv b, .rng d, .accept pt]) = callStarts τ ++ [.recv b] :=
      DY.Libsignal.Composed.Refinement.callStarts_append τ [.recv b, .rng d, .accept pt]
    intro i mv promote b' q hi hpath hcall hparse_q
    rcases Nat.lt_or_ge i ms.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length hlt.le] at hcall ⊢
      rw [hcs_app, List.getElem?_append_left (hlt_pre i mv promote hi hpath)] at hcall
      exact hmp'.2.2.2.1 i mv promote b' q hi hpath hcall hparse_q
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; cases Option.some.inj hpath
        have htk : (ms ++ [mBob]).take ms.length = ms := by simp
        rw [htk, DY.Libsignal.Composed.Refinement.matchedPrefix_callCount_eq hmp', hcs_app,
          List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hcall
        cases hcall
        rw [htk]
        refine ⟨fun h => Bool.noConfusion h, fun ⟨ek, hek_mem, heq⟩ => False.elim (hno_done q hparse_q ⟨ek, hek_mem, ?_⟩)⟩
        have hek_lt := TR.FreshSigma.stampsLt_of_mem_bobDoneBaseKeys (DY.Trace.le_refl _) htr_lt hek_mem
        rwa [TR.FreshSigma.gamma_updateFreshAt_of_stampsLt interpretation S g tr.length 32 d ek hek_lt] at heq
      · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
  have hx' : x ∈ preKeyRepresentations interpretation r S g' (ms ++ [mBob]) b :=
    preKeyRepresentations_mono_append
      (TR.FreshSigma.preKeyRepresentations_updateFreshAt_of_traceEntriesLt hx htr_lt 32 d)
  have hrm : (runMoves [mBob] tr).2 = mBob.vis tr := by simp [runMoves]
  have hread_blk : ∀ ev ∈ ([MachineEvent.recv b, .rng d, .accept pt]).zip (runMoves [mBob] tr).2,
      ev.2.kind = .recv →
      DY.Libsignal.Composed.Refinement.ReadOKWith (recvRepresentations interpretation r S g' (ms ++ [mBob]))
        (preKeyRepresentations interpretation r S g' (ms ++ [mBob])) ev.1 ev.2 := by
    rw [hrm, hvis]
    simp only [List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false]
    rintro ev (rfl | rfl | rfl) hk
    · exact hx'
    · cases hk
    · cases hk
  have hrecv0 : EventMatchesEntry interpretation r S g (.recv b)
      ⟨.recv, [x.ek, x.ct, x.msg] ++ (opk.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩ := by
    refine ⟨rfl, ?_⟩; dsimp only [eventBytes]
    rcases hsel with ⟨hpk, rfl⟩ | ⟨hw, hpk, rfl⟩ <;> refine ⟨hx.2.2.2.1, p, hp, ?_⟩ <;> simp [hpk, *]
  have hrecv' :=
    (TR.FreshSigma.eventMatchesEntry_updateFreshAt_of_visStampsLt interpretation r S g tr.length 32 d
      (.recv b) _ (visStampsLt_recv_bobStart hne hmp.2.1 (Nat.le_refl tr.length) hx hsel)).mpr hrecv0
  have hrng' : EventMatchesEntry interpretation r S g' (.rng d)
      ⟨.rng, [randTerm tr.length 32], .single, none⟩ := by
    refine ⟨rfl, ?_⟩; dsimp only [eventBytes, List.map]; unfold randTerm
    rw [TR.gamma_rand]; simp [g', TR.FreshSigma.updateFreshAt_self]
  have hm_lt : TR.FreshSigma.StampsLt interpretation S g tr.length m :=
    TR.FreshSigma.stampsLt_symDec hdec
      (TR.FreshSigma.stampsLt_parseTrSignalMsg (TR.FreshSigma.traceEntriesLt_knows htr_lt hx.2.2.1) hparse).2.2.2.1
  have hpt' : gamma interpretation S g' m = pt := by
    rw [TR.FreshSigma.gamma_updateFreshAt_of_stampsLt interpretation S g tr.length 32 d m hm_lt]; exact hpt
  have hF_blk : List.Forall₂ (EventMatchesEntry interpretation r S g')
      [.recv b, .rng d, .accept pt] (runMoves [mBob] tr).2 := by
    rw [hrm, hvis]
    exact .cons hrecv' (.cons hrng' (.cons ⟨rfl, by simp [eventBytes, hpt']⟩ .nil))
  exact DY.Libsignal.Composed.Refinement.matchedPrefix_append hmp' hrun' hrole' hpath' hread_blk hF_blk

theorem bobSaltSeed_some_of_not_implicitReject {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {used : Bool} {p : PreKeyFields}
    {x : PreKeyRep} {msg : TRSignalMsg}
    (hopk : p.preKeyId = none ∨ (r.withOpk = true ∧ used = false ∧ p.preKeyId = some r.opkId))
    (hparse : parseTrSignalMsg x.msg = some msg) (hctr : msg.counter.toNat ≤ TripleRatchet.maxForwardJumps)
    (hpq_ne : gamma interpretation S g msg.pqRatchet ≠ []) :
    ∃ keys c' st' salt seed, bobKeys r p x = some keys ∧
      TripleRatchet.consumeMessageKey (bobChain r keys msg) msg.counter = some (seed, c') ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr TripleRatchet.spqrB2A)
        msg.pqRatchet (preKeySpqrIndex p) = some (st', salt) ∧
      TR.bobSaltSeed r p x = some (salt, seed) ∧
      TR.bobMac r p x = some (TripleRatchet.computeMac (TripleRatchet.trMsgKeys salt seed).macKey
        (PQXDH.serializedIk (setupPublic r 0))
        (PQXDH.serializedIk (setupPublic r 2)) msg.wire) := by
  let opk : Option DY.Bytes := p.preKeyId.map fun _ => setupSecret r 6
  let keys := bobKeysOf r x opk
  have hbk : bobKeys r p x = some keys := by
    unfold bobKeys Symbolic.Swarm.Stage1Trials.bobOpk?
    rcases hopk with hnone | ⟨hw, _, hsome⟩ <;> simp [keys, opk, *]
  obtain ⟨c', hcmk⟩ :=
    TR.consumeMessageKey_index_zero msg.ratchetKey
      (TripleRatchet.createChain keys.rk msg.ratchetKey (setupSecret r 2)).2 msg.counter hctr 2
  obtain ⟨st', salt, hspqr, _⟩ :=
    TR.spqrRecv_init_b2a_of_gamma_ne_nil interpretation S g keys.pqr msg.pqRatchet (preKeySpqrIndex p) hpq_ne
  refine ⟨keys, c', st', salt, (TripleRatchet.kdfCk (TripleRatchet.chainKeyAt
      (TripleRatchet.createChain keys.rk msg.ratchetKey (setupSecret r 2)).2 msg.counter.toNat)).2,
    hbk, hcmk, hspqr, ?_, ?_⟩ <;>
  · (first | unfold TR.bobSaltSeed TR.bobChain | unfold TR.bobMac TR.bobChain)
    rw [tr_bobKeys_eq]
    simp only [hbk, hparse, Bind.bind, Option.bind, Pure.pure]
    rw [hcmk]; dsimp only; rw [hspqr]

theorem x25519LowOrder_false_of_gamma_notLow
    (i : ExternInterpretation) (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold i)
    (S : OpaqueSymbolSemantics) (g : Ghost) {L : DY.Bytes}
    (hNotLow : DY.X25519.isLowOrderKey ((gamma i S g L).map BitVec.toNat) = false) :
    TripleRatchet.x25519LowOrder L = false :=
  TR.RecvDecStep.SkippedVarLit.x25519LowOrder_false_of_gamma_eq_notLow i S g hEq rfl hNotLow

/-- Canonical exact-MAC/decryption pre-key representation witness for a received pre-key message. -/
abbrev ExactPreKeyRepWitness (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (b : HwBytes) (p : PreKeyFields)
    (x' : PreKeyRep) (pt : HwBytes) : Prop :=
  ∃ (x : PreKeyRep) (msg : TRSignalMsg) (salt seed pqSalt m : DY.Bytes), x.ct = x'.ct ∧
    x ∈ preKeyRepresentations interpretation r S g ms b ∧
    PQXDH.isCanonicalKey x.ek = true ∧
    parseTrSignalMsg x.msg = some msg ∧
    TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
    TR.bobSaltSeed r p x = some (salt, seed) ∧
    pqSalt.AttackerKnows (runTraceMoves r ms) ∧
    msg.mac = TripleRatchet.computeMac (TripleRatchet.trMsgKeys pqSalt seed).macKey
      (PQXDH.serializedIk (setupPublic r 0))
      (PQXDH.serializedIk (setupPublic r 2)) msg.wire ∧
    PQXDH.errToOption (DY.SymEnc.symDec (TripleRatchet.trMsgKeys pqSalt seed).cipherKey
      (TripleRatchet.trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
    gamma interpretation S g m = pt

/-- Hypothesis that an 8-byte MAC parsed from a pre-key representation is not SPQR-headed. -/
@[expose] def RpkNotSpqrMacHyp (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) : Prop :=
  ∀ {g : Ghost} {ms : List Move} {b : HwBytes} {p : PreKeyFields} {x' : PreKeyRep} {msg' : TRSignalMsg},
    parsePreKeyWire b = some p →
    x' ∈ preKeyRepresentations interpretation r S g ms b →
    parseTrSignalMsg x'.msg = some msg' →
    (gamma interpretation S g msg'.mac).length = 8 →
    MacInv.notSpqrHeaded msg'.mac

/-- Hypothesis constructing a canonical forged pre-key representation when the receive seed is
attacker-known. -/
@[expose] def RpkSeedAkHyp (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) : Prop :=
  ∀ {who : List Participant} {g : Ghost} {ms : List Move} {acc : List MachineEvent}
    {b ct_wire pt : HwBytes} {p : PreKeyFields} {x' : PreKeyRep} {msg' : TRSignalMsg}
    {keys' : PQXDH.HandshakeKeys} {seed' salt' st'' : DY.Bytes} {c' : TripleRatchet.RecvChain},
    MatchedPrefix interpretation r S who g ms acc →
    parsePreKeyWire b = some p →
    ¬ KyberMismatchOn interpretation r S g p x' →
    p.kyberCiphertext = some (kyberKey ct_wire) →
    ct_wire.length = 1568 →
    (p.preKeyId = none ∨ (r.withOpk = true ∧ p.preKeyId = some r.opkId)) →
    x' ∈ preKeyRepresentations interpretation r S g ms b →
    ¬ BobSessionStartCollidesOrImplicitRejects interpretation r S g ms p x' →
    bobKeys r p x' = some keys' →
    parseTrSignalMsg x'.msg = some msg' →
    TripleRatchet.consumeMessageKey (bobChain r keys' msg') msg'.counter = some (seed', c') →
    DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys'.pqr TripleRatchet.spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex p) = some (st'', salt') →
    TR.bobSaltSeed r p x' = some (salt', seed') →
    (gamma interpretation S g x'.ek).length = 32 →
    DY.X25519.leValue ((gamma interpretation S g x'.ek).map BitVec.toNat) < DY.X25519.p25519 →
    (DY.X25519.isLowOrderKey ((gamma interpretation S g x'.ek).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree (gamma interpretation S g x'.ek)) →
    TripleRatchet.x25519LowOrder msg'.ratchetKey = false →
    msg'.counter.toNat ≤ TripleRatchet.maxForwardJumps →
    gamma interpretation S g (TripleRatchet.computeMac (TripleRatchet.trMsgKeys salt' seed').macKey
        (PQXDH.serializedIk (setupPublic r 0))
        (PQXDH.serializedIk (setupPublic r 2)) msg'.wire) =
      gamma interpretation S g msg'.mac →
    interpretation DY.Libsignal.Refinement.aesCbcDecryptSymbol
      [gamma interpretation S g msg'.ciphertext,
       gamma interpretation S g (TripleRatchet.trMsgKeys salt' seed').cipherKey,
       (gamma interpretation S g (TripleRatchet.trMsgKeys salt' seed').iv).take 16] = some pt →
    gamma interpretation S g msg'.pqRatchet ≠ [] →
    seed'.AttackerKnows (runTraceMoves r ms) →
    ExactPreKeyRepWitness interpretation r S g ms b p x' pt

end Symbolic.Swarm.CREF.CliPure
