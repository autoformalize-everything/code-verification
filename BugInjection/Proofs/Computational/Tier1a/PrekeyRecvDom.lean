/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Top
public import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
public import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a
public import LibsignalBinary.Proofs.Cli.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkPureLaws
public import LibsignalBinary.Proofs.Cli.MainBridge3
public import LibsignalBinary.Proofs.Cli.MainBridge5
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.KyberFacts
public import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
public import BugInjection.Proofs.Computational.Tier1a.Bug02Accept
public import BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
public import BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionBuild5
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.RatchetKeys2
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run

/-!
# Zero-Excuse Fresh-Bob PreKey Domain, Evaluator, & `CliExtProtocol` Bridges

Bridges `PrekeyRecvExec` + `RecvMutPure` + `Hooks v2`'s
`cliExtProtocol_of_ratchetCore` for all 7 Tier 1a fresh-Bob PreKey receive
mutants (`Bug03`, `SmallSubgroup`, `Bug31`, `Bug02`, `Bug19`, `Bug22`, `Bug33`)
and provides the clean zero-excuse `CliExtProtocol` constructor reused by
`Historical/WeakState`. Zero `LibsignalBinary/` edits, zero `SampleNttExcuseCtx`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open CryptoGames CryptoGames.HKDF CryptoGames.HMAC
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi CryptoGames.MLKEM
open CryptoVerification.E2E
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Params recv recvKeyToSalt? spqrDeps spqrHkdfWith spqrV1 spqrV1Init
  spqrV1InitialStateFor spqrV1Assembled toSpqrModel
)
open CryptoVerification.LibsignalTripleRatchetRepr
open CryptoVerification.SignalSession
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm
open LibsignalBinary.Proofs.LinkBase LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Runtime.PanicHookSpec LibsignalBinary.Proofs.Wire.Spec
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
open LibsignalBinary.Proofs.Protocol.Placement
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym pqxdhDeriveKeys pqxdhInfoBytes hkdfExpand_96_length pqxdhAcceptEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 LibsignalBinary.Proofs.Protocol.Pqxdh3a
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom findReceiverChainIndexSpec find_receiver_chain_index_atom_ok
  findIdx_lt_length
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed ratchetConsumeMkStackNeed
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a
open LibsignalBinary.Proofs.Protocol.SessionEncode1
open LibsignalBinary.Proofs.Cli.Spec LibsignalBinary.Proofs.Cli.AddressParamDefs
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsTypes LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.MainDeps LibsignalBinary.Proofs.Cli.MainRunDefs
open LibsignalBinary.Proofs.Cli.MainExecDefs LibsignalBinary.Proofs.Cli.MainExecStartup
open LibsignalBinary.Proofs.Cli.MainExecStartup2 LibsignalBinary.Proofs.Cli.LinkBudgets
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv LibsignalBinary.Proofs.Cli.LinkExtProtocol1
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
open LibsignalBinary.Proofs.Cli.LinkExtProtocol LibsignalBinary.Proofs.Cli.LinkPureLaws
open LibsignalBinary.Proofs.Cli.MainBridge2 LibsignalBinary.Proofs.Cli.MainBridge3
open LibsignalBinary.Proofs.Cli.MainBridge5 LibsignalBinary.Proofs.Cli.MainBridge8
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdf_extract_atom_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitPhys handshakeInitSlots)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts
open BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
open BugInjection.Proofs.Computational.Tier1a.Bug03And31Accept
open BugInjection.Proofs.Computational.Tier1a.Bug02Accept
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
open BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
open BugInjection.Proofs.Computational.Tier1a.Witnesses

/-! ## 1. Pure `SessionDataParts`, `Bug22`, & Zero-Excuse `SessionTargetReady` -/

/-- Domain predicate for `Natural/Bug22`'s `consume_message_key` contract. -/
def bug22ConsumeMkDom (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (_msgType : MessageType) (rs : RatchetState) : Prop :=
  counter = ck.index ∧
  ∃ idx, rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some idx

theorem bug22ConsumeMk_seed_len_lt (F : ShaCompress) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : bug22ConsumeMkEval F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    mkg.seed.length < 2 ^ 61 := by
  unfold bug22ConsumeMkEval at hok
  split_ifs at hok with hEq
  · cases hf : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | none => rw [hf] at hok; exact LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok
    | some idx =>
      rw [hf] at hok; dsimp only at hok
      cases hg : rs.receiverChains[idx]? with
      | none => rw [hg] at hok; exact LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok
      | some rc =>
        rw [hg] at hok; injection hok with h1 _; injection h1 with h2; rw [← h2]
        simp only [ChainKey.messageKeys, CryptoGames.Ratchet.chainHmac,
          LibsignalBinary.Proofs.Protocol.CryptoHmacInit.hmacWith_length]
        decide
  · exact LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok

private theorem mem_set_or {α : Type} :
    ∀ (l : List α) (i : Nat) (v y : α), y ∈ l.set i v → y = v ∨ y ∈ l
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, v, y, h =>
    (List.mem_cons.mp h).elim Or.inl fun hy => Or.inr (List.mem_cons_of_mem _ hy)
  | x :: xs, i + 1, v, y, h =>
    (List.mem_cons.mp h).elim (fun hy => Or.inr (hy ▸ List.mem_cons_self ..))
      fun hy => (mem_set_or xs i v y hy).elim Or.inl
        fun hm => Or.inr (List.mem_cons_of_mem x hm)

private theorem mem_drop_imp {α : Type} :
    ∀ (n : Nat) (l : List α) (y : α), y ∈ l.drop n → y ∈ l
  | 0, _, _, h => h
  | _ + 1, [], _, h => by cases h
  | n + 1, _ :: xs, y, h => List.mem_cons_of_mem _ (mem_drop_imp n xs y h)

private theorem rcsSeedInv_evalDhRatchetStep {pops : CliProtocolModelOps}
    {rs rs1 : RatchetState} {theirEk : PublicKey} {tape : List (BitVec 8)}
    {ck : ChainKey} (hinv : RcsSeedInv rs.receiverChains)
    (hstep : evalDhRatchetStep pops rs theirEk tape = some (rs1, ck))
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    RcsSeedInv rs1.receiverChains := by
  unfold evalDhRatchetStep at hstep
  rw [hevict] at hstep; simp only [↓reduceIte] at hstep
  rcases hsc : rs.senderChain with _ | oldSc
  · rw [hsc] at hstep; cases hstep
  · rw [hsc] at hstep; dsimp only at hstep
    rcases hc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk
        oldSc.ratchetKey.privateKey with _ | ⟨rk1Bs, recvCk⟩
    · rw [hc1] at hstep; cases hstep
    · rw [hc1] at hstep; dsimp only at hstep; rw [dite_eq_iff] at hstep
      rcases hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases hc2 : pops.createChainEval rk1Bs theirEk _ with _ | ⟨rk2Bs, sendCk⟩
        · rw [hc2] at hstep; cases hstep
        · rw [hc2] at hstep; dsimp only at hstep
          injection hstep with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
          refine ⟨by simp [List.length_drop]; omega, fun rc hrc => ?_⟩
          have hm := mem_drop_imp _ _ rc hrc
          rw [List.mem_append, List.mem_singleton] at hm
          exact hm.elim (hinv.2 rc) fun he =>
            ⟨by simp [he], fun _ h => by rw [he] at h; cases h⟩
      · cases hstep

private theorem bug22ConsumeMk_preserves_rcsSeedInv {F : ShaCompress}
    {theirEk : PublicKey} {ck : ChainKey} {counter : BitVec 32}
    {msgType : MessageType} {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hinv : RcsSeedInv rs.receiverChains)
    (hdom : bug22ConsumeMkDom theirEk ck counter msgType rs)
    (hok : bug22ConsumeMkEval F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    RcsSeedInv rs'.receiverChains := by
  rcases hdom with ⟨hEq, idx, hidx⟩
  have hlt := findIdx_lt_length hidx
  have hget : rs.receiverChains[idx]? = some (rs.receiverChains[idx]'hlt) :=
    List.getElem?_eq_getElem hlt
  unfold bug22ConsumeMkEval at hok
  simp only [hEq, ↓reduceIte] at hok; rw [hidx] at hok; dsimp only at hok; rw [hget] at hok
  injection hok with _ hrs; subst hrs
  refine ⟨by simpa using hinv.1, fun rc hrc => ?_⟩
  rcases mem_set_or _ _ _ _ hrc with rfl | hm
  · exact hinv.2 (rs.receiverChains[idx]'hlt) (List.getElem_mem hlt)
  · exact hinv.2 rc hm

/-- Common `SessionDataParts` post-condition after SPQR `recv` + `applyTrProto`. -/
theorem sessionDataParts_of_spqrRecv_applyTr {sd : ProtoSessionData}
    {tr : TripleRatchet (List (BitVec 8))} {rs2 : RatchetState}
    {spqrOut : CryptoVerification.LibsignalSpqrV1.Recv}
    {salt : Salt}
    {sm : SignalMessage} (hp : SessionDataParts sd)
    (htight0 : TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState)
    (hrs2 : RcsSeedInv rs2.receiverChains)
    (hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt) :
    SessionDataParts (applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd) ∧
    SessionDataParts (let b := applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd
      { b with pendingPreKey := none, pendingKyberPreKey := none }) := by
  have hrv_m : (spqrV1 realCrypto.F realPqxdhPrims.K).recv tr.pqrState sm.pqRatchet =
      .ok (spqrOut.state, salt) := by
    unfold spqrV1 spqrV1Assembled toSpqrModel; dsimp only; rw [hrv]; dsimp only; rw [hsalt]
  have hpq2 := topStateTight_length_le realCrypto.F realPqxdhPrims.K
    (topStateTight_recv realCrypto.F realPqxdhPrims.K htight0 hrv_m)
  have hsc_ok : ∀ sc, (applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd).senderChain =
      some sc →
      (sc.senderRatchetKey.length = 0 ∨ sc.senderRatchetKey.length = 33) ∧
      (sc.senderRatchetKeyPrivate.length = 0 ∨ sc.senderRatchetKeyPrivate.length = 32) ∧
      (∀ ck', sc.chainKey = some ck' → ck'.key.length = 32) ∧ sc.messageKeys = [] := fun sc hsc => by
    dsimp only [applyTrProto] at hsc
    cases hsc0 : rs2.senderChain with
    | none => simp [hsc0] at hsc
    | some msc =>
      rw [hsc0] at hsc; injection hsc with hsc'; subst hsc'
      dsimp only [ProtoChainData.ofSenderChain]
      refine ⟨Or.inr (by simp [PublicKey.serialize]),
        Or.inr msc.ratchetKey.privateKey.bytes.toList_length, fun ck' hck => ?_, rfl⟩
      injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]
  exact ⟨⟨hp.1, hp.2.1, by simp [applyTrProto, keyToBytes32], hp.2.2.2.1, hpq2, hsc_ok,
      ⟨rs2.receiverChains, rfl, hrs2⟩, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩,
    ⟨hp.1, hp.2.1, by simp [applyTrProto, keyToBytes32], hp.2.2.2.1, hpq2, hsc_ok,
      ⟨rs2.receiverChains, rfl, hrs2⟩, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩

theorem sessionDataParts_hsTryDecrypt_bug22 {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {msgType : MessageType}
    {sName rName : List (BitVec 8)} {sDev32 rDev32 : BitVec 32}
    {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState)
    (hafter : ∀ tr, applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd)
    (hcmk : pops.consumeMkEval = bug22ConsumeMkEval)
    (hcmk_dom : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      (∀ ck, (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) →
        bug22ConsumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet) ∧
      ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none →
        ∀ rs1 ck, evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck) →
          bug22ConsumeMkDom sm.senderRatchetKey ck sm.counter msgType rs1))
    (hev : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm
      msgType sName sDev32 rName rDev32 tape = .ok (pt, sd''))
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    SessionDataParts sd'' := by
  unfold evalTryDecryptWithState at hev; rw [hcmk, hcommit] at hev; simp only [↓reduceIte] at hev
  rcases htr : pops.trExtract sd (evalIsSelfSend sd rName sName) with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev
    obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    obtain ⟨hdom_hit, hdom_step⟩ := hcmk_dom _ tr htr
    split at hev
    · cases hev
    · rename_i rs1 ck hcs
      have ⟨hrs1, hdom⟩ : RcsSeedInv rs1.receiverChains ∧
          bug22ConsumeMkDom sm.senderRatchetKey ck sm.counter msgType rs1 := by
        rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with _ | (_ | ck0)
        · rw [hf] at hcs; cases hcs
        · rw [hf] at hcs; exact ⟨rcsSeedInv_evalDhRatchetStep hr_inv0 hcs hevict, hdom_step hf rs1 ck hcs⟩
        · rw [hf] at hcs; injection hcs with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
          exact ⟨hr_inv0, hdom_hit ck0 hf⟩
      rcases hmk : bug22ConsumeMkEval realCrypto.F sm.senderRatchetKey ck sm.counter msgType rs1 with
        ⟨e_mk | mkg, rs2⟩
      · rw [hmk] at hev; cases e_mk <;> cases hev
      · rw [hmk] at hev; dsimp only at hev
        rcases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
            tr.pqrState sm.pqRatchet with e_rv | spqrOut
        · rw [hrv] at hev; cases e_rv <;> cases hev
        · rw [hrv] at hev; dsimp only at hev
          rcases hsalt : recvKeyToSalt? spqrOut.key with _ | salt
          · rw [hsalt] at hev; cases hev
          · rw [hsalt] at hev; dsimp only at hev; split_ifs at hev
            rcases hdec : aesCbcDecrypt CryptoGames.AES256.aes256Dec _ _ sm.ciphertext with _ | pt'
            · rw [hdec] at hev; cases hev
            · rw [hdec] at hev; injection hev with h'; rw [← (Prod.mk.inj h').2, hafter]
              exact (sessionDataParts_of_spqrRecv_applyTr hp htight0
                (bug22ConsumeMk_preserves_rcsSeedInv hrs1 hdom hmk) hrv hsalt).2

theorem sessionDataParts_of_pqxdhBobEval {acc :
      PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    {ourIk theirIk : IdentityKey} {ourIdSk : PrivateKey}
    {ourSpkKp ourRatchetKp : KeyPair} {theirEk : PublicKey}
    {kpkPub kpkSec ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    {sd0 : ProtoSessionData} {rReg lReg : BitVec 32}
    (hbob : pqxdhBobEvalOf acc cliSpqrInitB2A ourIk ourIdSk ourSpkKp theirIk
      theirEk kpkPub kpkSec ctBs ourOpkKp false ourRatchetKp = .ok sd0)
    (hlen : ∀ rk ck pqrKey,
      acc ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp = .ok (rk, ck, pqrKey) →
      rk.length = 32 ∧ pqrKey.length = 32) :
    let sd := { sd0 with remoteRegistrationId := rReg, localRegistrationId := lReg }
    SessionDataParts sd ∧
    TopStateTight realCrypto.F realPqxdhPrims.K sd.pqRatchetState ∧
    sd.sessionVersion = 4#32 ∧ sd.receiverChains = [] ∧
    sd.localIdentityPublic = ourIk.serialize ∧
    sd.remoteIdentityPublic = theirIk.serialize ∧
    (∃ sc, sd.senderChain = some sc ∧ sc.senderRatchetKey.length = 33 ∧
      sc.senderRatchetKeyPrivate.length = 32 ∧
      (∀ ck', sc.chainKey = some ck' → ck'.key.length = 32) ∧ sc.messageKeys = []) ∧
    sd.pendingPreKey = none ∧ sd.pendingKyberPreKey = none := by
  unfold pqxdhBobEvalOf at hbob
  cases hacc : acc ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | error e => rw [hacc] at hbob; cases hbob
  | ok trip =>
    rcases trip with ⟨rk, ck, pqrKey⟩
    rw [hacc] at hbob; injection hbob with hsd0; subst hsd0
    obtain ⟨hrk32, hpqr32⟩ := hlen rk ck pqrKey hacc
    have hspqr_eq : cliSpqrInitB2A false pqrKey =
        spqrV1Init realCrypto.F realPqxdhPrims.K .b2a (bytesToKey32 pqrKey) := by
      have h1 := cliSpqrInitB2A_initialState_ok false pqrKey
      unfold spqrV1Init spqrV1InitialStateFor; rw [h1]
    have htight : TopStateTight realCrypto.F realPqxdhPrims.K (cliSpqrInitB2A false pqrKey) := by
      rw [hspqr_eq]; exact topStateTight_init realCrypto.F realPqxdhPrims.K .b2a (bytesToKey32 pqrKey)
    dsimp only [LibsignalBinary.Proofs.Protocol.SessionBuild1.protoSessionNew]
    have hsc_inv :
        (ProtoChainData.ofSenderChain ⟨ourRatchetKp, ck⟩).senderRatchetKey.length = 33 ∧
        (ProtoChainData.ofSenderChain ⟨ourRatchetKp, ck⟩).senderRatchetKeyPrivate.length = 32 ∧
        (∀ ck', (ProtoChainData.ofSenderChain ⟨ourRatchetKp, ck⟩).chainKey = some ck' →
          ck'.key.length = 32) ∧
        (ProtoChainData.ofSenderChain ⟨ourRatchetKp, ck⟩).messageKeys = [] :=
      ⟨by simp [ProtoChainData.ofSenderChain, PublicKey.serialize],
       by simp [ProtoChainData.ofSenderChain, List.Vector.toList_length],
       fun ck' hck => by injection hck with h'; subst h'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
       rfl⟩
    refine ⟨⟨by simp [IdentityKey.serialize, PublicKey.serialize],
      by simp [IdentityKey.serialize, PublicKey.serialize],
      hrk32, by simp [PublicKey.serialize], topStateTight_length_le realCrypto.F realPqxdhPrims.K htight,
      fun sc hsc => by
        injection hsc with hsc'; subst hsc'
        exact ⟨Or.inr hsc_inv.1, Or.inr hsc_inv.2.1, hsc_inv.2.2.1, hsc_inv.2.2.2⟩,
      ⟨[], rfl, ⟨Nat.zero_le 5, nofun⟩⟩, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      htight, rfl, rfl, rfl, rfl, ⟨_, rfl, hsc_inv⟩, rfl, rfl⟩

theorem pqxdhDeriveKeys_lengths (F : ShaCompress) (secrets : List (BitVec 8)) :
    (pqxdhDeriveKeys F secrets).1.length = 32 ∧
    (pqxdhDeriveKeys F secrets).2.2.length = 32 := by
  unfold pqxdhDeriveKeys hkdf
  have h96 : (hkdfExpand F (hkdfExtract F none secrets) pqxdhInfoBytes 96).length = 96 :=
    hkdfExpand_96_length F _ _
  exact ⟨by simp [h96], by simp [h96]⟩

theorem evalIsSelfSend_false_of_pair (sd : ProtoSessionData) :
    evalIsSelfSend sd bobAddrName aliceAddrName = false := by
  unfold evalIsSelfSend
  cases decodeIdentityKey sd.localIdentityPublic
  · rfl
  · split_ifs
    · rfl
    · cases decodeIdentityKey sd.remoteIdentityPublic
      · rfl
      · exact isSameAccountBool_validPair validAddressPair_partyAddress .B _ _

/-- Bundled standard `CliProtocolModelOps` flags for fresh-Bob PreKey receive bridges. -/
structure FreshBobOpsOk (pops : CliProtocolModelOps) : Prop where
  ver : pops.allowSignalMsgVerifyMac := by trivial
  fmt : pops.allowAllocFormat := by trivial
  cmk : pops.allowConsumeMk := by trivial
  set : pops.allowSetSessionState := by trivial
  evict : pops.dhRatchetEvict = true := by rfl
  commit : pops.commitSpqrState = true := by rfl
  tryPred : ∀ sd_ sm mt rn rd ln ld tp, pops.tryDecryptPred sd_ sm mt rn rd ln ld tp :=
    by exact fun _ _ _ _ _ _ _ _ => trivial
  pm : pops.promoteMatch = cliProtocolOps.promoteMatch := by rfl
  pp : pops.promotePrev = cliProtocolOps.promotePrev := by rfl
  arch : pops.archiveCurrBounded = cliProtocolOps.archiveCurrBounded := by rfl
  pmb : pops.promoteMatchingBounded = cliProtocolOps.promoteMatchingBounded := by rfl
  trEx : pops.trExtract = cliProtocolOps.trExtract := by rfl
  trAfter : pops.trSessionAfter = cliProtocolOps.trSessionAfter := by rfl
  vmac : pops.verifyMacEval = cliProtocolOps.verifyMacEval := by rfl
  trPqr : ∀ pqr, TopStateTight realCrypto.F realPqxdhPrims.K pqr → pops.trPqrValid pqr :=
    by exact fun _ h => h

/-- Shared `TryDecryptWithStateBounded` builder from `SessionDataParts` and `pksmParse`. -/
theorem tryDecryptWithStateBounded_of_parts {pops : CliProtocolModelOps}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (sd : ProtoSessionData) (tp' : List (BitVec 8))
    (hp : SessionDataParts sd) (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hparse : pksmParse body = some pm) (hops : FreshBobOpsOk pops)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000))
    (htp : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption = some none → tp'.length ≥ 32)
    (hspqr_term : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState pm.message.pqRatchet)
    (hcmk_dom_hit : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      ∀ ck mt, (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption = some (some ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt tr.ratchet)
    (hcmk_dom_step : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption = some none →
      ∀ rs1 ck mt, evalDhRatchetStep pops tr.ratchet pm.message.senderRatchetKey tp' = some (rs1, ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt rs1) :
    TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K pops sd pm.message aliceAddrName bobAddrName tp' := by
  have hpair := validAddressPair_partyAddress
  have hcap_val : stdinCapBytes = 2 ^ 20 := rfl
  obtain ⟨_, _, _, hser_ge, hser_lt, hct_lt, hpq_lt, _⟩ := pksmParse_bounds hparse
  refine ⟨by rw [hp.1]; decide, by rw [hp.2.1]; decide, by decide,
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
    by omega, by simp only [List.length_cons] at hcap; omega,
    by simp only [List.length_cons] at hcap; omega,
    by simp only [List.length_cons] at hcap; unfold MAX_MALLOC_REQ; omega, fun selfS tr htr => ?_⟩
  obtain ⟨hrc_inv, htight, hmfj⟩ := htr_inv selfS tr htr
  obtain ⟨rcs, hrcs_eq, _⟩ := hp.2.2.2.2.2.2.1
  have hpq_le := topStateTight_length_le realCrypto.F realPqxdhPrims.K htight
  exact ⟨⟨rcs, hrcs_eq⟩, chainsOk_of_rcsSeedInv hrc_inv,
    fun hself => hmfj (hself.trans (evalIsSelfSend_false_of_pair sd)),
    fun rs1 ck hs => (chainsOk_of_hsEvalDhRatchetStep (chainsOk_of_rcsSeedInv hrc_inv) hs hops.evict).2,
    by omega, hops.trPqr _ htight, by have := hrc_inv.1; omega,
    fun rc' hr' g hg => by have := (hrc_inv.2 rc' hr').2 g hg; omega,
    htp selfS tr htr, Or.inr (hspqr_term selfS tr htr), hops.ver, hops.fmt, hops.cmk,
    hcmk_dom_hit selfS tr htr, hcmk_dom_step selfS tr htr⟩

/-- Zero-excuse generalization of `MainBridge8.sessionTargetReady_and_post_of_parts_for`. -/
theorem sessionTargetReady_and_post_of_parts_noExcuse
    {pops : CliProtocolModelOps} {body : List (BitVec 8)}
    {pm : PreKeySignalMessage} (sd : ProtoSessionData) (rc : BitVec 256)
    (hp : SessionDataParts sd)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hparse : pksmParse body = some pm)
    (hops : FreshBobOpsOk pops)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000))
    (hspqr_term : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState pm.message.pqRatchet)
    (hcmk_dom_hit : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      ∀ ck mt, (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption =
          some (some ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt tr.ratchet)
    (hcmk_dom_step : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption = some none →
      ∀ rs1 ck mt, evalDhRatchetStep pops tr.ratchet pm.message.senderRatchetKey
          (keyToBytes32 rc) = some (rs1, ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt rs1)
    (hpost : ∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') :
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      aliceAddrName aliceAddrDev bobAddrName bobAddrDev (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  have hbd := sessionDataBounded_of_parts hp
  have htd_bnd := tryDecryptWithStateBounded_of_parts sd (keyToBytes32 rc) hp hcap hparse hops
    htr_inv (fun _ _ _ _ => by simp [keyToBytes32]) hspqr_term hcmk_dom_hit hcmk_dom_step
  refine ⟨⟨hbd.1, hbd.2.2.2.2.2.2.2.2.1, hbd.2.1, hbd.2.2.1, htd_bnd,
    hops.tryPred _ _ _ _ _ _ _ _, hops.set,
    fun selfS tr htr rc' hr' => chainsOk_of_rcsSeedInv (htr_inv selfS tr htr).1 rc' hr',
    fun pt sd'' hev => ?_⟩, hpost⟩
  have hb' := hpost pt sd'' hev
  refine ⟨hb'.1, hb'.2.2.2.2.2.2.2.2.1, fun ch hch => ?_, fun ch hch => ?_⟩
  · obtain ⟨_, _, _, hlen, hmk_ok⟩ := hb'.2.2.2.2.2.2.2.2.2.1 ch hch
    refine ⟨hlen, fun mk hmk => ?_⟩
    obtain ⟨e1, e2, e3, h4⟩ := hmk_ok mk hmk; simp [e1, e2, e3, h4]
  · rw [(hb'.2.2.2.2.2.2.2.2.2.2.1 ch hch).2.2.2]; exact ⟨Nat.zero_le _, nofun⟩

/-! ## 2. Turnkey Zero-Excuse `CliExtProtocol` Builders (`Hooks v2`) -/

/-- Zero-excuse clean `CliProtocolModelOps` (`allowSampleNttExcuse := False`,
`spqrRecvTerminates := SpqrRecvNoHdrDom`). -/
noncomputable def recvCleanOps : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom (allowSetUnack := False)

/-- Zero-excuse `Pqxdh::accept` mutant `CliProtocolModelOps`. -/
noncomputable def recvPqxdhMutOps
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Prop)
    (acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))) :
    CliProtocolModelOps :=
  { cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
      cliProtocolOps.tryDecryptPred bobPre (pqxdhBobEvalOf acc cliSpqrInitB2A)
      cliProtocolOps.createChainEval
      ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩
      cliProtocolOps.consumeMkDom cliProtocolOps.verifyMacEval
      cliProtocolOps.deriveKeys (allowSetUnack := False) with
    bobPreDecapsOk := preDecapsOk }

/-- Zero-excuse `Natural/Bug19` `CliProtocolModelOps`. -/
noncomputable def recvBug19Ops : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
    cliProtocolOps.tryDecryptPred cliProtocolOps.bobPre cliProtocolOps.bobEval
    (bug19CreateChainEval realCrypto.F)
    ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩
    cliProtocolOps.consumeMkDom cliProtocolOps.verifyMacEval
    cliProtocolOps.deriveKeys (allowSetUnack := False)

/-- Zero-excuse `Natural/Bug22` `CliProtocolModelOps`. -/
noncomputable def recvBug22Ops : CliProtocolModelOps :=
  cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
    cliProtocolOps.tryDecryptPred cliProtocolOps.bobPre cliProtocolOps.bobEval
    cliProtocolOps.createChainEval
    ⟨bug22ConsumeMkEval, bug22ConsumeMk_seed_len_lt⟩ bug22ConsumeMkDom
    cliProtocolOps.verifyMacEval cliProtocolOps.deriveKeys
    (allowSetUnack := False)

theorem cliRecvProtocolExtSupp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hwire : WireSatisfiesModule pl)
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.ProtocolExtSupplement
      onExit pl ctx kyber1024Decaps := by
  have cf := LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies hfull.cryptoFull
  have hcfull := nonProtocol_to_cryptoFull hstat
  exact
    { subtle_black_box_dalek_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.subtle_black_box_u8_ok (Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)))
      subtle_black_box_hpke_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hwire.subtle_black_box_u8_ok (nonProtocol_to_wire hstat))
      kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_decaps_term_ok (Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl))
            65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536)) }

theorem roData_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0)
      (len := atom.size) (by omega) hrel hlen

/-- Vacuous `initialize_bob_session` handler when `bobPre := False`. -/
theorem cli_init_bob_vacuous {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Bool → KeyPair → Except SignalProtocolError ProtoSessionData)
    (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : IdentityKey) (oSk : PrivateKey) (oSpk : KeyPair) (tIk : IdentityKey)
    (tEk : PublicKey) (kPub kSec ctBs : List (BitVec 8)) (oOpk : Option KeyPair)
    (selfS : Bool) (rKp : KeyPair) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block preDecapsOk bobEval sretPtr pPtr
        ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk
        selfS rKp pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots
        cliProtocolOps.callStack (fun _ _ _ _ _ _ _ => False)) :=
  fun _ _ _ _ => Reaches.assert_pure (φ := False)
    (by dsimp only [initializeBobSessionSpec]
        exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
          ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
            (pure_elim fun h => pure_intro h.2.2.2.2.2.2.1)))))
    False.elim

/-- Shared `spqr_initial_state` B2A bounded callback. -/
theorem cli_spqr_init_b2a_of_nonProtocol (e : RecvEnv)
    (hrt : RuntimeSatisfiesModule e.pl)
    (hload : e.LoadedCtx ⊢
      CliNonProtocolLoaded e.pl e.phdrAddr e.tdataVaddr e.phdrBytes e.tdataBytes) :
    ∀ p a sr dqP dqA unauth ak pa sa,
      AbiCallOk e.onExit (e.pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.spqrInitialStateSym) e.mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec
          cliSpqrInitB2A e.m.Heap e.m.Block
          (65536 + Nat.max e.m.mallocStackNeed e.m.reallocStackNeed) 1572864 384
          p a sr dqP dqA unauth ak pa sa) :=
  fun p a sr dqP dqA unauth ak pa sa =>
    cli_spqr_initial_state_b2a_bounded_of_nonProtocol e.hfull hrt e.inp e.Q e.sp0 e.γ
      (e.toLoaded hload) e.toMaxLogOff e.toMCtx 1572864 384 (by decide) (by decide)
      p a sr dqP dqA unauth ak pa sa

/-- Shared `find_receiver_chain_index_atom_ok` callback. -/
theorem cli_find_rc_idx_of_loaded (e : RecvEnv)
    (hwire : WireSatisfiesModule e.pl)
    (hload : e.LoadedCtx ⊢
      CliNonProtocolLoaded e.pl e.phdrAddr e.tdataVaddr e.phdrBytes e.tdataBytes)
    (hprot : ProtocolCoreSubCtxs e.pl e.LoadedCtx)
    (hfind_ctx : e.LoadedCtx ⊢ ProtocolFindRecvChainCtx e.pl) :
    ∀ bufP tP dqR dqE rcs tEk,
      AbiCallOk e.onExit (e.pl.atomAddr findRecvChainIdxAtom.id) e.mainCtx
        (findReceiverChainIndexSpec e.m.Block bufP tP dqR dqE rcs tEk) :=
  fun bufP tP dqR dqE rcs tEk =>
    find_receiver_chain_index_atom_ok _ bufP tP dqR dqE rcs tEk e.hfull.protocolFull.core
      (e.toLoaded hprot.core) (e.toLoaded hfind_ctx)
      (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo (e.toLoaded hload)))
      e.toMaxLogOff (cliRecvProtocolExtSupp e.hfull hwire (e.toLoaded hload)).subtle_black_box_dalek_ok
      e.hfull.protocolFull.log_align e.hfull.protocolFull.log_bnd

/-- Bundled common contexts for `cliExtProtocol_recv_base`. -/
structure RecvBaseCtxs (e : RecvEnv) where
  hplFmt : CliRuntimeFmtPlacement e.pl
  hrt : RuntimeSatisfiesModule e.pl
  hwire : WireSatisfiesModule e.pl
  hload : e.LoadedCtx ⊢ CliNonProtocolLoaded e.pl e.phdrAddr e.tdataVaddr e.phdrBytes e.tdataBytes
  hprot : ProtocolCoreSubCtxs e.pl e.LoadedCtx
  hset : e.LoadedCtx ⊢ ProtocolSetSessionStateCtx e.pl
  hfind : e.LoadedCtx ⊢ ProtocolFindRecvChainCtx e.pl
  hcodecs : e.LoadedCtx ⊢ ProtocolCodecsCtx e.pl
  hderive : e.LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx e.pl
  hmkg : e.LoadedCtx ⊢ ProtocolMkgGenCtx e.pl
  hfmt : e.LoadedCtx ⊢ CliRuntimeFmtCtx e.pl

/-- Parameterized zero-excuse receive `CliExtProtocol` builder factoring all 15
shared `cliExtProtocol_of_ratchetCore` arguments. -/
theorem cliExtProtocol_recv_base (e : RecvEnv) (c : RecvBaseCtxs e)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Prop)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Bool → KeyPair → Except SignalProtocolError ProtoSessionData)
    (createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (consumeMk : ConsumeMkHook)
    (consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop)
    (hbob_ok : ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub
        kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk e.onExit (e.pl.symAddr initializeBobSessionSym) e.mainCtx
        (initializeBobSessionSpec e.m.Heap e.m.Block cliProtocolOps.bobPreDecapsOk
          bobEval sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
          kPub kSec ctBs oOpk selfS rKp pa sa cliProtocolOps.callPhys
          cliProtocolOps.callSlots cliProtocolOps.callStack bobPre))
    (hrc_ok : ∀ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
      AbiCallOk e.onExit (e.pl.symAddr rootKeyCreateChainSym) e.mainCtx
        (rootKeyCreateChainSpec e.m.Heap e.m.Block createChainEval sretPtr rkPtr
          tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa cliProtocolOps.callPhys
          cliProtocolOps.callSlots cliProtocolOps.callStack))
    (hcmk_ok : ∀ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
      AbiCallOk e.onExit (e.pl.symAddr ratchetConsumeMessageKeySym) e.mainCtx
        (ratchetConsumeMessageKeySpec realCrypto.F e.m.Heap e.m.Block e.abortPre
          sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr
          pa sa cliProtocolOps.consumeMkPhys cliProtocolOps.consumeMkSlots
          cliProtocolOps.callStack consumeMk.eval consumeMkDom)) :
    CliExtProtocol e.onExit e.pl e.mainCtx e.m realCrypto.F realPqxdhPrims.K
      (cliProtocolOpsWith False True SpqrRecvNoHdrDom True True True true
        cliProtocolOps.tryDecryptPred bobPre bobEval createChainEval consumeMk
        consumeMkDom cliProtocolOps.verifyMacEval cliProtocolOps.deriveKeys
        (allowSetUnack := False)) e.abortPre :=
  let hcodecsCore := Entails.trans c.hcodecs protocolCodecsCtx_to_core
  cliExtProtocol_of_ratchetCore (ExtraCtx := emp)
    (allowExcuse := False) (allowVerifyMac := True) (spqrRecvTerm := SpqrRecvNoHdrDom)
    (allowSetSessionState := True) (allowAllocFormat := True) (allowConsumeMk := True)
    (dhRatchetEvict := true) (tryDecryptPred := cliProtocolOps.tryDecryptPred)
    (bobPre := bobPre) (bobEval := bobEval) (createChainEval := createChainEval)
    (consumeMk := consumeMk) (consumeMkDom := consumeMkDom)
    (verifyMacEval := cliProtocolOps.verifyMacEval) (deriveKeys := cliProtocolOps.deriveKeys)
    (commitSpqrState := true) (allowSetUnack := False)
    e.hpl c.hplFmt c.hrt c.hwire rfl c.hload c.hprot (fun _ => c.hfmt)
    (fun hf => False.elim hf)
    (fun sr sl dq bs pa sa _ =>
      cli_signal_msg_try_from_of_ctx (ExtraCtx := emp) e.hpl c.hrt c.hwire c.hload c.hprot
        hcodecsCore sr sl dq bs pa sa)
    (fun _ => cli_pksm_try_from_of_ctx (ExtraCtx := emp) e.hpl c.hrt c.hwire c.hload c.hprot hcodecsCore)
    (fun hf => False.elim hf)
    (fun _ => cli_set_session_state_of_ctx (ExtraCtx := emp) e.hpl c.hload c.hprot c.hset)
    (fun _ => cli_signal_msg_verify_mac_of_ctx (ExtraCtx := emp) e.hpl c.hrt c.hwire c.hload c.hprot c.hcodecs)
    (cli_handshake_keys_derive_of_ctx (ExtraCtx := emp) e.hpl c.hload c.hprot c.hderive)
    hbob_ok (fun hf => False.elim hf) hrc_ok
    (fun _ => cli_mkg_generate_keys_of_ctx (ExtraCtx := emp) e.hpl c.hload c.hprot c.hmkg)
    (cli_ratchet_find_recv_ck_of_ctx (ExtraCtx := emp) e.hpl c.hwire c.hload c.hprot c.hfind)
    (fun _ => hcmk_ok)
    (fun p a sr dqP dqK params ePre pa sa =>
      cli_spqr_initial_state_of_nonProtocol e.hfull c.hrt e.inp e.Q e.sp0 e.γ
        (e.toLoaded c.hload) e.toMaxLogOff e.toMCtx p a sr dqP dqK params ePre pa sa)
    (fun stP msgP srP dqS dqM stB msgB pa sa =>
      cli_spqr_recv_noHdr_pool_of_nonProtocol e.hfull c.hrt c.hplFmt e.inp e.Q e.sp0 e.γ e.lseFlag
        (e.toLoaded c.hload) (e.toLoaded c.hfmt) e.toLse e.toMaxLogOff e.toMCtx
        stP msgP srP dqS dqM stB msgB pa sa)
    (fun hf => False.elim hf)

private theorem cli_init_bob_clean (e : RecvEnv) (hrt : RuntimeSatisfiesModule e.pl)
    (hwire : WireSatisfiesModule e.pl) (hplCanon : ProtocolPqxdhCanonPlacement e.pl)
    (hplTf : EdwardsTorsionFreePlacement e.pl)
    (hload : e.LoadedCtx ⊢ CliNonProtocolLoaded e.pl e.phdrAddr e.tdataVaddr e.phdrBytes e.tdataBytes)
    (hprot : ProtocolCoreSubCtxs e.pl e.LoadedCtx)
    (hpqxdh : e.LoadedCtx ⊢ ProtocolPqxdhAcceptCtx e.pl)
    (hbob : e.LoadedCtx ⊢ ProtocolInitBobSessionCtx e.pl)
    (hcanon : e.LoadedCtx ⊢ ProtocolPqxdhCanonCtx e.pl)
    (htf : e.LoadedCtx ⊢ EdwardsTorsionFreeCtx e.pl) :
    ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub
      kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk e.onExit (e.pl.symAddr initializeBobSessionSym) e.mainCtx
        (initializeBobSessionSpec e.m.Heap e.m.Block cliProtocolOps.bobPreDecapsOk
          cliProtocolOps.bobEval sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk
          tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cliProtocolOps.callPhys
          cliProtocolOps.callSlots cliProtocolOps.callStack cliProtocolOps.bobPre) :=
  cli_initialize_bob_session_of_ctxs (ExtraCtx := emp) (bobPre := cliProtocolOps.bobPre)
    e.hpl hrt hwire hplCanon hplTf hload hprot hpqxdh hbob hcanon htf
    (cli_spqr_init_b2a_of_nonProtocol e hrt hload)

/-- Zero-excuse clean `CliExtProtocol` constructor (`Bug33` & `WeakState`). -/
theorem cliExtProtocol_recv_clean {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hrat_full : LoadedCtx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K recvCleanOps abortPre :=
  let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, sp0, phnum, phdrBytes, tdataBytes,
    LoadedCtx, i, P, γ, lseFlag, featWord, hfull, inferInstance⟩
  cliExtProtocol_recv_base e
    ⟨hplFmt, hrt, hwire, hload, hprot, hset_ctx, hfind_ctx, hcodecs,
     Entails.trans hrat_full protocolRatchetPqxdhCtx_to_handshakeKeysDerive,
     Entails.trans hrat_full protocolRatchetPqxdhCtx_to_mkgGen, hfmt_load⟩
    cliProtocolOps.bobPre cliProtocolOps.bobEval cliProtocolOps.createChainEval
    ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩ cliProtocolOps.consumeMkDom
    (cli_init_bob_clean e hrt hwire hplCanon hplTf hload hprot
      (Entails.trans hrat_full protocolRatchetPqxdhCtx_to_pqxdhAccept)
      (Entails.trans hrat_full protocolRatchetPqxdhCtx_to_initBobSession) hcanonCtx htfCtx)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) e.hpl hrt hwire hload hprot
      (Entails.trans hrat_full protocolRatchetPqxdhCtx_to_rootKeyCreateChain))
    (cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) (consumeMkDom := cliProtocolOps.consumeMkDom)
      e.hpl hrt hwire htls rfl hload hprot hfind_ctx
      (Entails.trans hrat_full protocolRatchetPqxdhCtx_to_consumeMk) hroLoc)

/-- Zero-excuse `Pqxdh::accept` mutant `CliExtProtocol` constructor (`Bug03`,
`SmallSubgroup`, `Bug31`, `Bug02`). -/
theorem cliExtProtocol_recv_pqxdhMut (e : RecvEnv) (c : RecvBaseCtxs e) {tlsIdx : Nat}
    (preDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Bool)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey →
      PublicKey → List (BitVec 8) → Option KeyPair → Prop)
    (acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (htls : MuslRustTlsPhdrLayout e.phdrAddr e.phnum e.tdataVaddr tlsIdx e.phdrBytes e.tdataBytes)
    (hbob_ctx : e.LoadedCtx ⊢ ProtocolInitBobSessionCtx e.pl)
    (hrc_ctx : e.LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx e.pl)
    (hcmk_ctx : e.LoadedCtx ⊢ ProtocolConsumeMkCtx e.pl)
    (hroLoc : e.LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx e.pl)
    (haccept_ok : ∀ sretAccPtr paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec
        ctBs oOpk selfS pa sa,
      bobPre oIk oSk oSpk tIk tEk ctBs oOpk → kSec.length = 3168 →
      AbiCallOk e.onExit (e.pl.symAddr pqxdhAcceptSym) e.mainCtx
        (pqxdhAcceptSpecOf (preDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk)
          (acc oSk oSpk tIk tEk kSec ctBs oOpk) e.m.Heap e.m.Block sretAccPtr
          paramsPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub kSec ctBs
          oOpk selfS pa sa pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed
          (4944 + pqxdhAcceptSubStack e.m))) :
    CliExtProtocol e.onExit e.pl e.mainCtx e.m realCrypto.F realPqxdhPrims.K
      (recvPqxdhMutOps preDecapsOk bobPre acc) e.abortPre := by
  have hbase := cliExtProtocol_recv_base e c
    (fun _ _ _ _ _ _ _ => False) (pqxdhBobEvalOf acc cliSpqrInitB2A)
    cliProtocolOps.createChainEval
    ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩ cliProtocolOps.consumeMkDom
    (cli_init_bob_vacuous e.m cliProtocolOps.bobPreDecapsOk (pqxdhBobEvalOf acc cliSpqrInitB2A))
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) e.hpl c.hrt c.hwire c.hload c.hprot hrc_ctx)
    (cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) (consumeMkDom := cliProtocolOps.consumeMkDom)
      e.hpl c.hrt c.hwire htls rfl c.hload c.hprot c.hfind hcmk_ctx hroLoc)
  refine { hbase with
    initialize_bob_session_ok := fun _ => ?_
    initialize_bob_session_stuck := fun hf => False.elim hf }
  intro sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk
    kPub kSec ctBs oOpk selfS rKp pa sa rb cap hsp hneed
  refine Reaches.assert_pure
      (φ := bobPre oIk oSk oSpk tIk tEk ctBs oOpk ∧ kSec.length = 3168) ?_
      fun ⟨hbp, hk3168⟩ => ?_
  · dsimp only [initializeBobSessionSpec, RecipientParamsOwn, KemKeyPairOwn]
    refine (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans (pure_sepConj_elim_left fun h1 =>
        (sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans (sepExists_elim fun _ =>
          (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
            ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
              ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
                ((sepConj_elim_left _ _).trans
                  (pure_elim fun h2 => pure_intro ⟨h1.2.2.2.2.2.2.1, h2.2.2⟩))))))))))))
  have hms : e.m.mallocStackNeed = 4880 := rfl
  have hrs : e.m.reallocStackNeed = 4960 := rfl
  have hfs : e.m.freeStackNeed = 1680 := rfl
  have hbob_ctx_m := e.toLoaded hbob_ctx
  have hro480_m : e.mainCtx ⊢ ptsTo
      (e.pl.atomAddr LibsignalBinary.Generated.Protocol.cst16_off480AtomId)
      .discarded LibsignalBinary.Generated.Protocol.cst16_off480Atom.bytes :=
    Entails.trans (Entails.trans (e.toLoaded c.hprot.session)
      (by unfold ProtocolSessionCoreCtx; sep_cancel))
      (Entails.trans (ro_alias_cst16_off480 e.hfull.protocolFull.core)
        (roData_ptsTo (atom := LibsignalBinary.Generated.Protocol.cst16_off480Atom)))
  have hok := initialize_bob_session_mutant_ok preDecapsOk acc cliSpqrInitB2A e.m
    sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub
    kSec ctBs oOpk selfS rKp pa sa cliProtocolOps.callPhys
    cliProtocolOps.callSlots cliProtocolOps.callStack
    pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed (4944 + pqxdhAcceptSubStack e.m)
    e.hfull.protocolFull.core.sym_50
    (fun off => e.hfull.protocolFull.core.no_veneers initializeBobSessionAtom.id off)
    (Entails.trans hbob_ctx_m (by unfold ProtocolInitBobSessionCtx; sep_cancel))
    (Entails.trans (Entails.trans hbob_ctx_m (by unfold ProtocolInitBobSessionCtx; sep_cancel))
      (roData_ptsTo (atom := LibsignalBinary.Generated.Protocol.cst16_off470Atom)))
    hro480_m
    (Entails.trans (Entails.trans hbob_ctx_m (by unfold ProtocolInitBobSessionCtx; sep_cancel))
      (roData_ptsTo (atom := LibsignalBinary.Generated.Protocol.cst16_off490Atom)))
    c.hrt (nonProtocol_to_runtime (e.toLoaded c.hload)) e.toMCtx
    (cli_spqr_init_b2a_of_nonProtocol e c.hrt c.hload)
    (fun sretP selfP kpP ckP dqKp sd kp ck pa' sa' =>
      session_state_with_sender_chain_sym_ok e.m sretP selfP kpP ckP dqKp .full sd kp ck pa' sa'
        sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
        (sessionStateWithSenderChainStackNeed e.m) e.hfull.protocolFull.core c.hrt
        (e.toLoaded c.hprot.core) (e.toLoaded c.hprot.session) (e.toLoaded c.hprot.allocDrop)
        (nonProtocol_to_runtime (e.toLoaded c.hload)) e.toMCtx
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    (fun pkP pk pa' sa' =>
      LibsignalBinary.Proofs.Protocol.CoreCurve.public_key_serialize_sym_ok
        e.m pkP dqP pk pa' sa' e.hfull.protocolFull.core c.hrt
        (e.toLoaded c.hprot.core) (nonProtocol_to_runtime (e.toLoaded c.hload)) e.toMCtx)
    (fun sretAccPtr =>
      haccept_ok sretAccPtr pPtr ctBoxPtr dqP dqCt oIk oSk oSpk tIk tEk kPub
        kSec ctBs oOpk selfS pa sa hbp hk3168)
    (by dsimp only [cliProtocolOps, pqxdhAcceptPhysNeed, initBobPostAcceptPhysNeed]; decide)
    (by dsimp only [cliProtocolOps, pqxdhAcceptSlotsNeed, initBobPostAcceptSlotsNeed]; decide)
    (by dsimp only [cliProtocolOps, pqxdhAcceptSubStack, initBobPostAcceptSubStack,
          sessionStateWithSenderChainStackNeed]; rw [hms, hrs, hfs]; decide)
  exact (hok.conseq (Nat.le_refl cliProtocolOps.callStack)
    (fun _ => by
      dsimp only [initializeBobSessionSpec,
        LibsignalBinary.Proofs.Protocol.Pqxdh4a.initializeBobSessionSpec]
      exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, trivial, h8, h9⟩))
    (fun _ _ => by
      dsimp only [initializeBobSessionSpec,
        LibsignalBinary.Proofs.Protocol.Pqxdh4a.initializeBobSessionSpec]
      exact Entails.rfl)) rb cap hsp hneed

/-- Zero-excuse `Natural/Bug19` `CliExtProtocol` constructor. -/
theorem cliExtProtocol_recv_bug19 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hpqxdh_ctx : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hcmk_ctx : LoadedCtx ⊢ ProtocolConsumeMkCtx pl)
    (hroLoc : LoadedCtx ⊢ ProtocolRatchetPanicLocRoCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcode19 : LoadedCtx ⊢ CodeAtomLoaded bug19CreateChainAtom pl)
    (hro180 : LoadedCtx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom pl)
    (hsym19 : pl.symAddr rootKeyCreateChainSym = pl.atomAddr bug19CreateChainAtom.id)
    (hnoVen19 : ∀ off, pl.veneerAt bug19CreateChainAtom.id off = none)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K recvBug19Ops abortPre := by
  let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, sp0, phnum, phdrBytes, tdataBytes,
    LoadedCtx, i, P, γ, lseFlag, featWord, hfull, inferInstance⟩
  refine cliExtProtocol_recv_base e
    ⟨hplFmt, hrt, hwire, hload, hprot, hset_ctx, hfind_ctx, hcodecs, hderive_ctx, hmkg_ctx, hfmt_load⟩
    cliProtocolOps.bobPre cliProtocolOps.bobEval (bug19CreateChainEval realCrypto.F)
    ⟨cliProtocolOps.consumeMkEval, cliProtocolOps.consumeMk_seed_len_lt⟩ cliProtocolOps.consumeMkDom
    (cli_init_bob_clean e hrt hwire hplCanon hplTf hload hprot hpqxdh_ctx hbob_ctx hcanonCtx htfCtx)
    ?_
    (cli_ratchet_consume_mk_of_ctxs (ExtraCtx := emp) (consumeMkDom := cliProtocolOps.consumeMkDom)
      e.hpl hrt hwire htls rfl hload hprot hfind_ctx hcmk_ctx hroLoc)
  intro sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa
  rw [hsym19]
  have hms : e.m.mallocStackNeed = 4880 := rfl
  have hfs : e.m.freeStackNeed = 1680 := rfl
  have hnp := e.toLoaded hload
  have hsha := cli_sha256_compress_of_nonProtocol hfull i P sp0 γ hnp e.toMCtx
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := e.onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := e.onExit) hfull hnp
  have hcrypto := cliProtocolExtCrypto_of_nonProtocol hfull i P sp0 γ hnp e.toMCtx
  have hsupp := cliRecvProtocolExtSupp (onExit := e.onExit) hfull hwire hnp
  have hok := bug19_root_key_create_chain_atom_ok e.m realCrypto.F sretPtr rkPtr
    tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa cliProtocolOps.callPhys
    cliProtocolOps.callSlots cliProtocolOps.callStack
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps]; decide)
    (by dsimp only [cliProtocolOps]; rw [hms, hfs]; decide)
    (e.toLoaded hcode19) (e.toLoaded hro180) hnoVen19
    (fun ptr => dealloc_no_refund_in_runtime_ctx e.m ptr 32 (pa - mallocPhysCost 32)
      (sa - mallocSlotsCost 32) hfull.protocolFull.core (nonProtocol_to_runtime hnp) e.toMCtx)
    (fun dst => LibsignalBinary.Proofs.Protocol.CoreCurve.private_key_calculate_agreement_sym_ok
      e.m dst oPrivPtr tRkPtr dqP dqT oPriv tRk pa sa hfull.protocolFull.core hrt hcrypto
      (e.toLoaded hprot.core) (protocolExtRoCtx_to_mergedRo (nonProtocol_to_protocolExtRo hnp))
      (nonProtocol_to_runtime hnp) e.toMCtx hsupp.subtle_black_box_dalek_ok)
    (fun op dp => hkdf_extract_atom_ok realCrypto.F
      (e.m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) op 0#64 dp .full .full none _
      (e.toLoaded hprot.crypto) hfull.protocolFull.core.no_veneers (hsha _ _) hmc hms_)
    (fun hp ip op => hkdf_expand_multi_info_atom_ok realCrypto.F
      (e.m.Heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)) hp ip
      (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_180Atom.id)
      op .full .full .discarded _ _ 64 (e.toLoaded hprot.crypto)
      hfull.protocolFull.core.no_veneers (hsha _ _) hmc hms_)
  exact hok.conseq (Nat.le_refl cliProtocolOps.callStack)
    (fun _ => by
      dsimp only [rootKeyCreateChainSpec,
        LibsignalBinary.Proofs.Protocol.RatchetKeys2.rootKeyCreateChainSpec]
      exact sepConj_mono_left _ (pure_elim fun h =>
        pure_intro ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩))
    (fun _ _ => by
      dsimp only [rootKeyCreateChainSpec,
        LibsignalBinary.Proofs.Protocol.RatchetKeys2.rootKeyCreateChainSpec]
      exact Entails.rfl)

/-- Zero-excuse `Natural/Bug22` `CliExtProtocol` constructor. -/
theorem cliExtProtocol_recv_bug22 {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hset_ctx : LoadedCtx ⊢ ProtocolSetSessionStateCtx pl)
    (hfind_ctx : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hcodecs : LoadedCtx ⊢ ProtocolCodecsCtx pl)
    (hderive_ctx : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hpqxdh_ctx : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hbob_ctx : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hrc_ctx : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hmkg_ctx : LoadedCtx ⊢ ProtocolMkgGenCtx pl)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hcode22 : LoadedCtx ⊢ CodeAtomLoaded bug22ConsumeMkAtom pl)
    (hsym22 : pl.symAddr ratchetConsumeMessageKeySym = pl.atomAddr bug22ConsumeMkAtom.id)
    (hnoVen22 : ∀ off, pl.veneerAt bug22ConsumeMkAtom.id off = none)
    (hcanonCtx : LoadedCtx ⊢ ProtocolPqxdhCanonCtx pl)
    (htfCtx : LoadedCtx ⊢ EdwardsTorsionFreeCtx pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl := by exact {})
    (hplTf : EdwardsTorsionFreePlacement pl := by exact {}) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortPre := CliAbortPre (CliAbortTidEnv pl P tp tdataBytes)
    CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K recvBug22Ops abortPre := by
  have _ := tlsIdx
  let e : RecvEnv := ⟨pl, entryAddr, phdrAddr, tdataVaddr, sp0, phnum, phdrBytes, tdataBytes,
    LoadedCtx, i, P, γ, lseFlag, featWord, hfull, inferInstance⟩
  refine cliExtProtocol_recv_base e
    ⟨hplFmt, hrt, hwire, hload, hprot, hset_ctx, hfind_ctx, hcodecs, hderive_ctx, hmkg_ctx, hfmt_load⟩
    cliProtocolOps.bobPre cliProtocolOps.bobEval cliProtocolOps.createChainEval
    ⟨bug22ConsumeMkEval, bug22ConsumeMk_seed_len_lt⟩ bug22ConsumeMkDom
    (cli_init_bob_clean e hrt hwire hplCanon hplTf hload hprot hpqxdh_ctx hbob_ctx hcanonCtx htfCtx)
    (cli_root_key_create_chain_of_ctx (ExtraCtx := emp) e.hpl hrt hwire hload hprot hrc_ctx) ?_
  intro sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa rb cap hsp hneed
  refine Reaches.assert_pure
      (φ := dqCk = .full ∧ bug22ConsumeMkDom ek ck ctr mt rs ∧ rs.maxForwardJumps ≤ 25000) ?_
      fun ⟨hdq, hdom, hmj⟩ => ?_
  · dsimp only [ratchetConsumeMessageKeySpec]
    exact (sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans
      ((sepConj_elim_right _ _).trans ((sepConj_elim_left _ _).trans
        (pure_elim fun h => pure_intro
          ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩))))
  subst hdq; rw [hsym22]
  have hms : e.m.mallocStackNeed = 4880 := rfl
  have hrs : e.m.reallocStackNeed = 4960 := rfl
  have hfs : e.m.freeStackNeed = 1680 := rfl
  have hnp := e.toLoaded hload
  have hsha := cli_sha256_compress_of_nonProtocol hfull i P sp0 γ hnp e.toMCtx
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := e.onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := e.onExit) hfull hnp
  have hok := bug22_consume_message_key_eq_idx_ok realCrypto.F e.m PANIC_HOOK_STACK
    sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqA rs ek ck ctr mt addr pa sa
    hdom.1 hdom.2 (e.toLoaded hcode22) hnoVen22
    (fun pa' sa' => hrt.rust_alloc_ok e.m pa' sa' (nonProtocol_to_runtime hnp) e.toMCtx)
    (fun ptr sz pa' sa' => dealloc_no_refund_in_runtime_ctx e.m ptr sz pa' sa'
      hfull.protocolFull.core (nonProtocol_to_runtime hnp) e.toMCtx)
    (hrt.rust_no_alloc_shim_ok (onExit := e.onExit) (nonProtocol_to_runtime hnp))
    (cli_find_rc_idx_of_loaded e hwire hload hprot hfind_ctx)
    (fun pa' sa' srP kP dP dqK dqD k d => hmac_sha256_atom_ok realCrypto.F (e.m.Heap pa' sa')
      srP kP dP dqK dqD k d (e.toLoaded hprot.crypto) hfull.protocolFull.core.no_veneers
      (hsha pa' sa') hmc hms_)
  have hok_eval : (bug22ConsumeMkEval realCrypto.F ek ck ctr mt rs).1 =
      .ok (ck.messageKeys realCrypto.F) := by
    rcases hdom with ⟨hEq, idx, hidx⟩
    unfold bug22ConsumeMkEval; simp only [hEq, ↓reduceIte]; rw [hidx]; dsimp only
    rw [List.getElem?_eq_getElem (findIdx_lt_length hidx)]
  have hphys_le : ratchetConsumeMkPhysNeed rs ck ctr ≤ cliProtocolOps.consumeMkPhys := by
    unfold ratchetConsumeMkPhysNeed cliProtocolOps; rw [hdom.1]
    simp only [BitVec.lt_irrefl, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod,
      ↓reduceIte, Nat.not_lt_zero, Nat.zero_add]
    dsimp only [LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_PHYS,
      mallocPhysCost, reallocPhysCost]; decide
  have hslots_le : ratchetConsumeMkSlotsNeed rs ck ctr ≤ cliProtocolOps.consumeMkSlots := by
    unfold ratchetConsumeMkSlotsNeed cliProtocolOps; rw [hdom.1]
    simp only [BitVec.lt_irrefl, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod,
      ↓reduceIte, Nat.not_lt_zero, Nat.zero_add]
    dsimp only [LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_SLOTS,
      mallocSlotsCost, reallocSlotsCost]; decide
  have hstk_le : ratchetConsumeMkStackNeed e.m PANIC_HOOK_STACK ≤ cliProtocolOps.callStack := by
    dsimp only [cliProtocolOps, ratchetConsumeMkStackNeed, PANIC_HOOK_STACK]
    rw [hms, hrs, hfs]; decide
  exact (hok.conseq hstk_le
    (fun _ => by
      dsimp only [ratchetConsumeMessageKeySpec, Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
      rw [hok_eval]; simp only [reduceCtorEq, ↓reduceIte, sepConj_emp]
      exact sepConj_mono_left _ (pure_elim fun
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, h17, h18⟩ =>
        pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          Nat.le_trans hphys_le h17, Nat.le_trans hslots_le h18⟩))
    (fun _ _ => by
      dsimp only [ratchetConsumeMessageKeySpec, Bug22ConsumeMk.ratchetConsumeMessageKeySpecOf]
      cases hres : bug22ConsumeMkEval realCrypto.F ek ck ctr mt rs with
      | mk r rs' =>
        have hr : r = .ok (ck.messageKeys realCrypto.F) := by
          have := congrArg Prod.fst hres; rw [hok_eval] at this; exact this.symm
        rw [hr]; simp only [reduceCtorEq, ↓reduceIte]
        refine sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        exact sepConj_mono_left _ (pure_elim fun ⟨h1, h2⟩ => pure_intro ⟨by omega, by omega⟩)))
    rb cap hsp hneed

/-! ## 3. Unified Pure Witness, `trExtract`, Accept-Length, & FS Helpers -/

theorem clampScalarBytes_eq_ratchet (sk : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalarBytes sk.toList =
      (CryptoGames.Ratchet.clampScalar sk).toList := by
  rcases sk with ⟨s, hs⟩
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hs; done)
  rfl

theorem curveKeyPairDecode_keyPairOf (sk : List.Vector (BitVec 8) 32) :
    curveKeyPairDecode (djbKey (keyPairOf realCrypto sk).publicKey.bytes) sk.toList =
      .ok (keyPairOf realCrypto sk) := by
  unfold curveKeyPairDecode; rw [deserialize_djbKey]
  simp only [sk.toList_length, ↓reduceDIte, Except.ok.injEq]
  unfold keyPairOf; dsimp only; congr 2; exact Subtype.ext (clampScalarBytes_eq_ratchet sk)

theorem kemKeyPairOpt_kyberKey (pub : List.Vector (BitVec 8) 1568)
    (sec : List.Vector (BitVec 8) 3168) :
    kemKeyPairOpt (kyberKey pub) (0x08#8 :: sec.toList) = some (pub.toList, sec.toList) := by
  unfold kemKeyPairOpt kyberKey; simp [pub.toList_length, sec.toList_length]

theorem trExtract_fields {sd : ProtoSessionData} {selfS : Bool}
    {tr : TripleRatchet (List (BitVec 8))} (htr : trExtract sd selfS = .ok tr) :
    tr.pqrState = sd.pqRatchetState ∧
    tr.ratchet.receiverChains = sd.receiverChains.filterMap protoReceiverChainDecode? ∧
    (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000) := by
  unfold trExtract at htr; split_ifs at htr with h32
  · cases hsc : protoOptSenderChainDecode sd.senderChain with
    | error _ => rw [hsc] at htr; cases htr
    | ok _ =>
      rw [hsc] at htr; dsimp only at htr
      cases hl : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey sd.localIdentityPublic with
      | error _ => rw [hl] at htr; cases htr
      | ok _ =>
        rw [hl] at htr; dsimp only at htr
        cases hr : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode sd.remoteIdentityPublic with
        | error _ => rw [hr] at htr; cases htr
        | ok optR =>
          rw [hr] at htr; cases optR with
          | none => cases htr
          | some _ =>
            injection htr with h'; subst h'
            exact ⟨rfl, rfl, fun hf => by subst hf; dsimp only [trMaxForwardJumps]; decide⟩

theorem trExtract_rcs_eq {sd : ProtoSessionData} {selfS : Bool}
    {tr : TripleRatchet (List (BitVec 8))} (htr : trExtract sd selfS = .ok tr) :
    tr.ratchet.receiverChains = sd.receiverChains.filterMap protoReceiverChainDecode? :=
  (trExtract_fields htr).2.1

theorem trExtract_inv_of_bobParts {pops : CliProtocolModelOps}
    (htrEx : pops.trExtract = cliProtocolOps.trExtract) {sd : ProtoSessionData}
    (ht : TopStateTight realCrypto.F realPqxdhPrims.K sd.pqRatchetState)
    (hrc : sd.receiverChains = []) :
    ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000) := by
  rw [htrEx]; intro selfS tr htr
  obtain ⟨hpqr, hrcs, hmfj⟩ := trExtract_fields htr
  exact ⟨by simp [hrcs, hrc, RcsSeedInv], hpqr ▸ ht, hmfj⟩

theorem spqrRecvNoHdrDom_of_bobSd {sd : ProtoSessionData} {msgBs : List (BitVec 8)}
    (hbool : spqrRecvNoHdrDomBool sd.pqRatchetState msgBs = true) :
    ∀ selfS tr, cliProtocolOps.trExtract sd selfS = .ok tr →
      SpqrRecvNoHdrDom tr.pqrState msgBs :=
  fun _ _ htr => (trExtract_fields htr).1 ▸ spqrRecvNoHdrDom_of_bool_true hbool

theorem spqrRecvNoHdrDom_of_pops (pops : CliProtocolModelOps)
    (htrEx : pops.trExtract = cliProtocolOps.trExtract)
    (hspqr : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    {sd : ProtoSessionData} {msgBs : List (BitVec 8)}
    (hbool : spqrRecvNoHdrDomBool sd.pqRatchetState msgBs = true) :
    ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState msgBs := by
  rw [htrEx, hspqr]; exact spqrRecvNoHdrDom_of_bobSd hbool

theorem applyTrProto_trSessionAfter_of {pops : CliProtocolModelOps}
    (hsa : pops.trSessionAfter = cliProtocolOps.trSessionAfter)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) :
    applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd := by
  rw [hsa]; change applyTrProto tr (trSessionAfter sd) = _
  unfold trSessionAfter; split_ifs
  · cases protoOptSenderChainDecode sd.senderChain <;> rfl
  · rfl

theorem pkMeta_of_canonical {pm : PreKeySignalMessage} {m : PreKeyMessageFields}
    (hparse : pksmParse m.bytes = some pm) (hin : m.inner.length < 2 ^ 64)
    (hinner : (match SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
      | .ok sm => sm.messageVersion == 4#8
      | .error _ => false) = true)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes) :
    pkToE? pm = some m ∧ pm.message.messageVersion = 4#8 ∧
    (wirePrekey :: m.bytes).length ≤ stdinCapBytes := by
  cases htry : SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
  | error _ => rw [htry] at hinner; cases hinner
  | ok inner =>
    rw [htry] at hinner; simp only [beq_iff_eq] at hinner
    obtain ⟨pm', hparse', hpk', hmsg', _⟩ := (pksmParse_canonical_bytes m hin).2 inner htry
    have hpm := Option.some.inj (hparse'.symm.trans hparse); subst hpm
    exact ⟨hpk', by rw [hmsg']; exact hinner, hcap⟩

theorem preKeyMsg_bytes_len_le (m : PreKeyMessageFields)
    (h1 : (Prost.uint32Field 1 m.opkId).length ≤ 16)
    (h5 : (Prost.uint32Field 5 (some m.regId)).length ≤ 16)
    (h6 : (Prost.uint32Field 6 (some m.spkId)).length ≤ 16)
    (h7 : (Prost.uint32Field 7 (some m.kpkId)).length ≤ 16)
    (h4 : (Prost.varint m.inner.length).length ≤ 16)
    (hin : m.inner.length ≤ 100000) :
    (wirePrekey :: m.bytes).length ≤ stdinCapBytes := by
  simp only [PreKeyMessageFields.bytes, ProtoPreKeySignalMessage.encode, Prost.bytesField,
    djbKey, kyberKey, List.length_cons, List.length_append, List.Vector.toList_length]
  have hk2 : (Prost.key 2 2).length + (Prost.varint (32 + 1)).length ≤ 16 := by decide +kernel
  have hk3 : (Prost.key 3 2).length + (Prost.varint (32 + 1)).length ≤ 16 := by decide +kernel
  have hk4 : (Prost.key 4 2).length ≤ 16 := by decide +kernel
  have hk8 : (Prost.key 8 2).length + (Prost.varint (1568 + 1)).length ≤ 16 := by decide +kernel
  have hcap : stdinCapBytes = 1048576 := rfl
  omega

theorem inner0_tryFrom_v4 :
    (match SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec Witnesses.inner0Bytes with
      | .ok sm => sm.messageVersion == 4#8 | .error _ => false) = true := by decide +kernel

theorem innerOpk0_tryFrom_v4 :
    (match SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec Witnesses.innerOpk0Bytes with
      | .ok sm => sm.messageVersion == 4#8 | .error _ => false) = true := by decide +kernel

theorem cleanPksm0_meta :
    pkToE? cleanPksm0 = some cleanMsg0 ∧ cleanPksm0.message.messageVersion = 4#8 ∧
    (wirePrekey :: cleanMsg0.bytes).length ≤ stdinCapBytes :=
  pkMeta_of_canonical cleanPksm0_eq (by decide) inner0_tryFrom_v4
    (preKeyMsg_bytes_len_le cleanMsg0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

theorem highBitPksm_meta :
    pkToE? highBitPksm = some highBitMsg0 ∧ highBitPksm.message.messageVersion = 4#8 ∧
    (wirePrekey :: highBitMsg0.bytes).length ≤ stdinCapBytes :=
  pkMeta_of_canonical highBitPksm_eq (by decide) inner0_tryFrom_v4
    (preKeyMsg_bytes_len_le highBitMsg0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

theorem cleanPksmOpk0_meta :
    pkToE? cleanPksmOpk0 = some cleanMsgOpk0 ∧ cleanPksmOpk0.message.messageVersion = 4#8 ∧
    (wirePrekey :: cleanMsgOpk0.bytes).length ≤ stdinCapBytes :=
  pkMeta_of_canonical cleanPksmOpk0_eq (by decide) innerOpk0_tryFrom_v4
    (preKeyMsg_bytes_len_le cleanMsgOpk0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide))

theorem ite_err_eq_ok {α β : Type} {p : Prop} [Decidable p] {e : α} {t : Except α β} {x : β}
    (h : (if p then .error e else t) = .ok x) : t = .ok x := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · cases h
  · exact h

theorem pqxdhDeriveKeys_eq_lengths {F : ShaCompress} {secrets rk pqr : List (BitVec 8)}
    {ck : ChainKey} (h : pqxdhDeriveKeys F secrets = (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  have hl := pqxdhDeriveKeys_lengths F secrets; rw [h] at hl; exact hl

theorem pqxdhAcceptEval_lengths {oSk : PrivateKey} {oSpk : KeyPair}
    {tIk : IdentityKey} {tEk : PublicKey} {kSec ctBs : List (BitVec 8)}
    {oOpk : Option KeyPair} {rk : List (BitVec 8)} {ck : ChainKey} {pqr : List (BitVec 8)}
    (h : pqxdhAcceptEval realCrypto.F kyber1024Decaps oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold pqxdhAcceptEval at h
  have h := ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h)))
  cases oOpk with
  | none => cases ctBs with
    | nil => cases h
    | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok h)))
  | some _ =>
    dsimp only at h; split at h
    · cases h
    · cases ctBs with
      | nil => cases h
      | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok h)))

theorem pqxdhPatchAcceptEval_lengths {ci di : Bool} {oSk : PrivateKey}
    {oSpk : KeyPair} {tIk : IdentityKey} {tEk : PublicKey}
    {kSec ctBs : List (BitVec 8)} {oOpk : Option KeyPair}
    {rk : List (BitVec 8)} {ck : ChainKey} {pqr : List (BitVec 8)}
    (h : pqxdhPatchAcceptEval ci di realCrypto.F kyber1024Decaps oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold pqxdhPatchAcceptEval at h
  have h := ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h)))
  cases oOpk with
  | none => cases ctBs with
    | nil => cases h
    | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok h)))
  | some _ =>
    dsimp only at h; split at h
    · cases h
    · cases ctBs with
      | nil => cases h
      | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok h)))

theorem smallSubgroupAcceptEval_lengths {oSk : PrivateKey} {oSpk : KeyPair}
    {tIk : IdentityKey} {tEk : PublicKey} {kSec ctBs : List (BitVec 8)}
    {oOpk : Option KeyPair} {rk : List (BitVec 8)} {ck : ChainKey} {pqr : List (BitVec 8)}
    (h : smallSubgroupAcceptEval realCrypto.F kyber1024Decaps oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold smallSubgroupAcceptEval at h
  have h := ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h))
  cases oOpk with
  | none => cases ctBs with
    | nil => cases h
    | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h))))
  | some _ =>
    dsimp only at h; split at h
    · cases h
    · cases ctBs with
      | nil => cases h
      | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h))))

theorem bug02AcceptEval_lengths {oSk : PrivateKey} {oSpk : KeyPair}
    {tIk : IdentityKey} {tEk : PublicKey} {kSec ctBs : List (BitVec 8)}
    {oOpk : Option KeyPair} {rk : List (BitVec 8)} {ck : ChainKey} {pqr : List (BitVec 8)}
    (h : bug02AcceptEval realCrypto.F kyber1024Decaps oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr)) :
    rk.length = 32 ∧ pqr.length = 32 := by
  unfold bug02AcceptEval at h
  have h := ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h)))
  cases oOpk with
  | none => cases ctBs with
    | nil => cases h
    | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h))))
  | some _ =>
    dsimp only at h; split at h
    · cases h
    · cases ctBs with
      | nil => cases h
      | cons _ _ => exact pqxdhDeriveKeys_eq_lengths (Except.ok.inj (ite_err_eq_ok (ite_err_eq_ok (ite_err_eq_ok h))))

/-- Extracts `bobSd0`, `bobSd = mkBobSd bobSd0`, `SessionDataParts`, identity
equalities, `senderChain`/pending fields, and `SpqrRecvNoHdrDom` witness. -/
theorem bobSd_of_spqrBool {accFast acc :
    PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → List (BitVec 8) → Option KeyPair →
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8))}
    (hacc_eq : accFast = acc)
    (hlen : ∀ oSk oSpk tIk tEk kSec ctBs oOpk rk ck pqr,
      acc oSk oSpk tIk tEk kSec ctBs oOpk = .ok (rk, ck, pqr) →
      rk.length = 32 ∧ pqr.length = 32)
    (theirEk : PublicKey) (ctBs : List (BitVec 8)) (opk : Option KeyPair)
    (msgPq : List (BitVec 8))
    (hbool : (match evalBobFast accFast theirEk ctBs opk with
      | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState msgPq
      | .error _ => false) = true) :
    ∃ bobSd0 bobSd,
      pqxdhBobEvalOf acc cliSpqrInitB2A bobIk0 bobIdSk0 bobSpkKp0 aliceIk0
        theirEk kpk9.pub.toList kpk9.sec.toList ctBs opk false bobSpkKp0 = .ok bobSd0 ∧
      mkBobSd bobSd0 = bobSd ∧
      (SessionDataParts bobSd ∧
        TopStateTight realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState ∧
        bobSd.sessionVersion = 4#32 ∧ bobSd.receiverChains = []) ∧
      bobSd.localIdentityPublic = bobIk0.serialize ∧
      bobSd.remoteIdentityPublic = aliceIk0.serialize ∧
      (∃ sc, bobSd.senderChain = some sc ∧ sc.senderRatchetKey.length = 33 ∧
        sc.senderRatchetKeyPrivate.length = 32 ∧
        (∀ ck', sc.chainKey = some ck' → ck'.key.length = 32) ∧ sc.messageKeys = []) ∧
      bobSd.pendingPreKey = none ∧ bobSd.pendingKyberPreKey = none ∧
      spqrRecvNoHdrDomBool bobSd.pqRatchetState msgPq = true ∧
      evalBobFast accFast theirEk ctBs opk = .ok bobSd := by
  cases hbob : evalBobFast accFast theirEk ctBs opk with
  | error e => rw [hbob] at hbool; cases hbool
  | ok bobSd =>
    rw [hbob] at hbool
    have hbob_real : (pqxdhBobEvalOf acc cliSpqrInitB2A bobIk0 bobIdSk0 bobSpkKp0
        aliceIk0 theirEk kpk9.pub.toList kpk9.sec.toList ctBs opk false
        bobSpkKp0).map mkBobSd = .ok bobSd := by
      have h1 := hbob; unfold evalBobFast at h1
      rw [hacc_eq, funext (fun u => funext (fun k => spqrInitB2AFast_eq u k))] at h1
      exact h1
    cases hraw : pqxdhBobEvalOf acc cliSpqrInitB2A bobIk0 bobIdSk0 bobSpkKp0
        aliceIk0 theirEk kpk9.pub.toList kpk9.sec.toList ctBs opk false bobSpkKp0 with
    | error e => rw [hraw] at hbob_real; cases hbob_real
    | ok sd0 =>
      rw [hraw] at hbob_real; injection hbob_real with hmk
      obtain ⟨hp, ht, hv, hrc, hlik, hrik, hsc, hpp, hpkp⟩ :=
        sessionDataParts_of_pqxdhBobEval (rReg := 1111#32) (lReg := 2222#32) hraw
          (fun _ _ _ h => hlen _ _ _ _ _ _ _ _ _ _ h)
      subst hmk
      exact ⟨sd0, _, rfl, rfl, ⟨hp, ht, hv, hrc⟩, hlik, hrik, hsc, hpp, hpkp, hbool, rfl⟩

theorem tryDecryptHs_err_of_fast {pops : CliProtocolModelOps}
    {ccFast : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    {cmk : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType →
      RatchetState → Except SignalProtocolError MessageKeyGenerator × RatchetState}
    {bobSd : ProtoSessionData} {sm : SignalMessage} {tape : List (BitVec 8)}
    (hops : FreshBobOpsOk pops) (hcc : ccFast = pops.createChainEval) (hcmk : pops.consumeMkEval = cmk)
    (hlik : bobSd.localIdentityPublic = bobIk0.serialize)
    (hrik : bobSd.remoteIdentityPublic = aliceIk0.serialize)
    (herr : hrmIsErr (evalTryDecryptHsFast ccFast cmk bobSd sm .preKey
      FastPEParams.partyAddrsAB false tape) = true) :
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd sm .preKey
      aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
      (bobAddrDev.zeroExtend 32) tape = .err := by
  have h1 := evalTryDecryptHsFast_eq hops.trEx hops.trAfter hcc hcmk.symm hops.evict
    hops.commit hops.vmac bobSd sm .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
    bobAddrName (bobAddrDev.zeroExtend 32) abSendAddrs_eq_partyAddrsAB
    (evalIsSelfSend_false_of_iks hlik hrik) tape
  rw [← h1]
  cases hres : evalTryDecryptHsFast ccFast cmk bobSd sm .preKey FastPEParams.partyAddrsAB false tape with
  | err => rfl
  | ok _ => rw [hres] at herr; cases herr
  | panic => rw [hres] at herr; cases herr

theorem tryDecryptHs_ok_of_fast {pops : CliProtocolModelOps}
    {ccFast : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    {cmk : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType →
      RatchetState → Except SignalProtocolError MessageKeyGenerator × RatchetState}
    {bobSd : ProtoSessionData} {sm : SignalMessage} {tape : List (BitVec 8)}
    (hops : FreshBobOpsOk pops) (hcc : ccFast = pops.createChainEval) (hcmk : pops.consumeMkEval = cmk)
    (hlik : bobSd.localIdentityPublic = bobIk0.serialize)
    (hrik : bobSd.remoteIdentityPublic = aliceIk0.serialize)
    (hok : hrmIsOk (evalTryDecryptHsFast ccFast cmk bobSd sm .preKey
      FastPEParams.partyAddrsAB false tape) = true) :
    ∃ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd sm .preKey
        aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) tape = .ok (pt, sd'') := by
  have h1 := evalTryDecryptHsFast_eq hops.trEx hops.trAfter hcc hcmk.symm hops.evict
    hops.commit hops.vmac bobSd sm .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
    bobAddrName (bobAddrDev.zeroExtend 32) abSendAddrs_eq_partyAddrsAB
    (evalIsSelfSend_false_of_iks hlik hrik) tape
  rw [← h1]
  cases hres : evalTryDecryptHsFast ccFast cmk bobSd sm .preKey FastPEParams.partyAddrsAB false tape with
  | ok v => exact ⟨v.1, v.2, rfl⟩
  | err => rw [hres] at hok; cases hok
  | panic => rw [hres] at hok; cases hok

theorem cliRun_recv_3 (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (body tape : List (BitVec 8))
    (hres : resolveOwnAddress? entries [] = some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (DirValidRead entries [] [] addressFileBytes ∧
        ∀ pm, pksmParse body = some pm →
          hops.decPrekeyDom entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape) ∧
    cliRunEval hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (match pksmParse body with
       | none => .err
       | some pm =>
         match hops.decPrekeyEval entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3, c4, c5, c6) =>
           .ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                  kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt)) := by
  unfold cliRunDom cliRunEval; rw [hres]; exact ⟨rfl, rfl⟩

/-- Shared `cliExecPre` + `cliExecEval` finisher for custom PreKey `hops`
(`Bug33` and `WeakState`). Takes opaque `fs0` to avoid unfolding `initFsState`. -/
theorem cliExec_recv_prekey_ok {hops : CliHrmModelOps} {fs0 : FsState}
    {body : List (BitVec 8)} {rc : BitVec 256} {pm : PreKeySignalMessage}
    {pt : List (BitVec 8)} {c1 c2 c3 c4 c5 c6 : DirChanges}
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hparse : pksmParse body = some pm)
    (hown : resolveOwnAddress? fs0.entries [] = some (bobAddrName, bobAddrDev))
    (hdvr_addr : DirValidRead fs0.entries [] [] addressFileBytes)
    (hdom_dec : hops.decPrekeyDom fs0.entries pm aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 rc))
    (heval_dec : hops.decPrekeyEval fs0.entries pm aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 rc) =
      .ok (pt, c1, c2, c3, c4, c5, c6))
    (hcv : CommitStoresValid fs0.entries
      { identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
        kyberLastResort := c4, oneTime := c5, sessions := c6 }) :
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
      (keyToBytes32 rc) (wirePrekey :: body) =
      .exited 0 pt (fsView { fs0 with
        entries := commitStoresEntries fs0.entries
          { identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
            kyberLastResort := c4, oneTime := c5, sessions := c6 } }) := by
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops fs0.entries aliceAddrName bobAddrName
    aliceAddrDev bobAddrDev body (keyToBytes32 rc) hown
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    (.recv (partyAddress .A)) (partyAddress .A) fs0 (keyToBytes32 rc) (wirePrekey :: body)
    (validCliAddress_of_pair validAddressPair_partyAddress .A) rfl (by simp [keyToBytes32]; decide)
    (by dsimp only [cmdWithinStdinCap]; exact decide_eq_true hcap)
    (by simp [cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]
        change cliRunDom hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
          (3#8 :: body) (keyToBytes32 rc)
        rw [hdom3, hparse]
        exact ⟨hdvr_addr, fun pm' hpm' => Option.some.inj hpm' ▸ hdom_dec⟩)
    (by intro st' out' hok
        dsimp only [cmdToCallVal, cmdEffInput, wirePrekey] at hok
        change cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
          (3#8 :: body) (keyToBytes32 rc) = _ at hok
        rw [hev3, hparse] at hok; dsimp only at hok; rw [heval_dec] at hok
        injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcv)
  refine ⟨hpre, ?_⟩
  rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]
  change (match cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {}
      (3#8 :: body) (keyToBytes32 rc) with
    | .panic => Outcome.aborted | .err => .exited 1 [] (fsView fs0)
    | .ok (st', out) => .exited 0 out (fsView { fs0 with
        entries := commitStoresEntries fs0.entries st' })) = _
  rw [hev3, hparse]; dsimp only; rw [heval_dec]

def spk7Rec : PqSignedKey := ⟨spk7Priv, spk7Sig, 0#64⟩

/-- Shared Bob-side FS facts for `pqRecvInputs realPEParams st (wirePrekey :: body) rc`. -/
theorem pqRecv_bobFs_basic {st : PqParty}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hparty : st.party = .B) (hme : st.me = bobMe)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hspk : List.lookup 7#32 st.signed = some spk7Rec)
    (hkot : List.lookup 9#32 st.kyberOneTime = none)
    (hklr : List.lookup 9#32 st.kyberLastResort = some (kpk9, seen))
    (body : List (BitVec 8)) (rc : BitVec 256) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    resolveOwnAddress? fs0.entries [] = some (bobAddrName, bobAddrDev) ∧
    evalGetIdentityKeyPair fs0.entries [] = some (bobIk0, bobIdSk0) ∧
    evalGetLocalRegId fs0.entries [] = some 2222#32 ∧
    evalPeerIdentity fs0.entries [] aliceAddrName = some st.peerId ∧
    evalGetSignedPreKey fs0.entries [] 7#32 =
      some ⟨7#32, djbKey (keyPairOf realCrypto spk7Priv).publicKey.bytes,
        spk7Priv.toList, spk7Sig.toList, 0#64⟩ ∧
    evalGetKyberPreKey fs0.entries [] [] 9#32 =
      some ⟨9#32, kyberKey kpk9.pub, 0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩ ∧
    (∀ bs, dirGetOpt fs0.entries sessionsDirBytes [] (addressTextBytes aliceAddrName aliceAddrDev) =
      some bs → bs ≠ [] → recvMutStoresSpqrOps.sessDeserBounded bs) := by
  intro inp fs0
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      st (wirePrekey :: body) rc :=
    (pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: body) rc).symm
  have hother : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other = partyAddress .A := by
    rw [hparty]; rfl
  have hme_addr : addrOfParty (partyAddress .A) (partyAddress .B) st.party = partyAddress .B := by
    rw [hparty]; rfl
  have hst_ev := storesEval_pqInputsFor hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.1; rw [hme_addr] at h1; exact h1
  · dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.1; rw [hme] at h1
    change evalGetIdentityKeyPair _ [] =
      some (⟨(keyPairOf realCrypto Witnesses.bobIdPriv).publicKey⟩,
        (keyPairOf realCrypto Witnesses.bobIdPriv).privateKey) at h1
    rw [RecvMutPure.keyPairOf_bobIdPriv] at h1; exact h1
  · dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.1; rw [hme] at h1; exact h1
  · dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother, aliceAddrName]
    have h1 := hst_ev.2.2.2.1; rw [hother] at h1; exact h1
  · dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.2.2.1 7#32; rw [hspk] at h1; exact h1
  · dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.2.2.2.2 9#32; rw [hkot, hklr] at h1; exact h1
  · intro bs hg hne
    dsimp only [fs0] at hg; rw [hinp_eq] at hg; unfold pqRecvInputsFor at hg; rw [hother] at hg
    have hg' : dirGetOpt (initFsState (cliProcessInputs (pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .A)) []
        (keyToBytes32 rc) (wirePrekey :: body)))).entries sessionsDirBytes []
        (addressTextBytes (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).name)
          (BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other).device)) =
        some bs := by rw [hother]; exact hg
    exact sessDeserBounded_pqInputsFor cliProtocolFullLawsFor_holds hpair hdom'
      (cmd := .recv (partyAddress .A)) (coins := keyToBytes32 rc)
      (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil hg' hne

/-- Shared `DirValidRead` and `SpkFileBounded` facts on `fs0.entries`. -/
theorem pqRecv_bobFs_valid {st : PqParty} (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    DirValidRead fs0.entries [] [] addressFileBytes ∧
    DirValidRead fs0.entries sessionsDirBytes [] (addressTextBytes aliceAddrName aliceAddrDev) ∧
    DirValidRead fs0.entries identitiesDirBytes [] aliceAddrName ∧
    DirValidRead fs0.entries [] [] idKeyPairFileBytes ∧
    DirValidRead fs0.entries [] [] regIdFileBytes ∧
    (∀ id : BitVec 32,
      DirValidRead fs0.entries signedPreKeysDirBytes [] (decimalBytes id.toNat) ∧
      SpkFileBounded fs0.entries signedPreKeysDirBytes [] (decimalBytes id.toNat)) ∧
    (∀ id : BitVec 32, DirValidRead fs0.entries oneTimePreKeysDirBytes [] (decimalBytes id.toNat)) ∧
    (∀ id : BitVec 32,
      DirValidRead fs0.entries oneTimeKyberDirBytes [] (decimalBytes id.toNat) ∧
      SpkFileBounded fs0.entries oneTimeKyberDirBytes [] (decimalBytes id.toNat) ∧
      DirValidRead fs0.entries lastResortKyberDirBytes [] (decimalBytes id.toNat) ∧
      SpkFileBounded fs0.entries lastResortKyberDirBytes [] (decimalBytes id.toNat) ∧
      DirValidRead fs0.entries lastResortKyberDirBytes []
        (decimalBytes id.toNat ++ baseKeysSuffixBytes)) := by
  intro inp fs0
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      st (wirePrekey :: body) rc :=
    (pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: body) rc).symm
  have hother : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other = partyAddress .A := by
    rw [hparty]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := st) (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
  refine ⟨hdvr.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .A) (validCliAddress_of_pair hpair .A) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
    fun id => ⟨ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.1 id [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 id)⟩,
    fun id => ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.1 id [] nofun,
    fun id => ⟨ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.1 id [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 id [] nofun),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.1 id [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 id [] rfl),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.2 id [] nofun⟩⟩

/-- Shared `evalMarkKyberUsed` evaluation for last-resort `kpk9` (`seen = []` or
arbitrary `seen` within `fileCapBytes` not containing `(7#32, baseKey)`). -/
theorem pqRecv_markKyberUsed_ok {st : PqParty}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hparty : st.party = .B) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hkot : List.lookup 9#32 st.kyberOneTime = none)
    (hklr : List.lookup 9#32 st.kyberLastResort = some (kpk9, seen))
    (body : List (BitVec 8)) (rc : BitVec 256) (bk : PublicKey)
    (hcap_seen : 37 * seen.length ≤ fileCapBytes)
    (hlen37 : ((baseKeysBytes seen).length % 37 != 0) = false)
    (hhas : hasChunk37 (baseKeysBytes seen) (leBytes32 7#32 ++ bk.serialize) = false) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    evalMarkKyberUsed fs0.entries [] [] 9#32 7#32 bk =
      (true, [], [(decimalBytes 9 ++ baseKeysSuffixBytes,
        baseKeysBytes seen ++ (leBytes32 7#32 ++ bk.serialize))]) := by
  intro inp fs0
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      st (wirePrekey :: body) rc :=
    (pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: body) rc).symm
  have hother : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other = partyAddress .A := by
    rw [hparty]; rfl
  have hd_all := dirGetOpt_pqInputsFor (W := realPEParams) (aA := partyAddress .A)
    (aB := partyAddress .B) (st := st) (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair hdom'
    nil_dirs_bundle bundleFlat_nil
  have hkot_fs : dirGetOpt fs0.entries oneTimeKyberDirBytes [] (decimalBytes 9) = some [] := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h2 := hd_all.2.2.2.2.2.2.2.1 9#32; rw [hkot] at h2; exact h2
  have hklr_fs : dirGetOpt fs0.entries lastResortKyberDirBytes []
      (decimalBytes 9 ++ baseKeysSuffixBytes) = some (baseKeysBytes seen) := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h2 := hd_all.2.2.2.2.2.2.2.2.2 9#32; rw [hklr] at h2
    simp only [hcap_seen, ↓reduceIte] at h2; exact h2
  unfold evalMarkKyberUsed
  rw [show (9#32 : BitVec 32).toNat = 9 from rfl]; dsimp only; rw [hkot_fs, hklr_fs]
  simp only [hlen37, hhas, Bool.false_eq_true, ↓reduceIte, dirUpsert]

/-! ## 4. Fresh-Bob `handshakeDecPrekey` Domain & Evaluation Bridge -/

/-- Shared `kyberLastResort` commit-channel witness for `kpk9` with empty `seen`. -/
theorem kyberCommitChannel_kpk9 {st : PqParty} {m : PreKeyMessageFields} {bk : PublicKey}
    (hkot : List.lookup 9#32 st.kyberOneTime = none)
    (hklr : List.lookup 9#32 st.kyberLastResort = some (kpk9, []))
    (hm_kpk : m.kpkId = 9#32) (hm_spk : m.spkId = 7#32) (hbk : bk = ⟨m.baseKey⟩) :
    (∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
      (([] : List (List (BitVec 8) × List (BitVec 8))),
       [(decimalBytes 9 ++ baseKeysSuffixBytes, leBytes32 7#32 ++ bk.serialize)]) =
      ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
    ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
      ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
        37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
        (([] : List (List (BitVec 8) × List (BitVec 8))),
         [(decimalBytes 9 ++ baseKeysSuffixBytes, leBytes32 7#32 ++ bk.serialize)]) =
        ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes,
          baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))])) := by
  refine Or.inr ⟨(fun k hk => by rw [hm_kpk, hkot] at hk; cases hk),
    kpk9, [], (by rw [hm_kpk]; exact hklr), (by decide), (by simp), ?_⟩
  rw [hm_kpk, hm_spk, hbk]; unfold baseKeysBytes djbKey PublicKey.serialize
  simp [show (9#32 : BitVec 32).toNat = 9 from rfl,
    show le32 7#32 = leBytes32 7#32 by decide, show djbType = 5#8 from rfl]

/-- Bundled fresh-Bob `PqParty` hypotheses (`bobSt0`, `bobSt0Opk`). -/
structure FreshBobSt (st : PqParty) : Prop where
  hdom : PqxdhPartyInSpecDomain realPEParams st
  hparty : st.party = .B := by rfl
  hsess : st.session = none := by rfl
  hpeer : st.peerId = none := by rfl
  hme : st.me = bobMe := by rfl
  hspk : List.lookup 7#32 st.signed = some spk7Rec := by rfl
  hkot : List.lookup 9#32 st.kyberOneTime = none := by rfl
  hklr : List.lookup 9#32 st.kyberLastResort = some (kpk9, []) := by rfl

/-- Fresh-Bob PreKey receive bridge: discharges `cliExecPre` AND evaluates
`cliExecEval` to the exact mutant outcome for all 6 clean-HRM PreKey bugs. -/
theorem cliExec_freshBob_prekey_bridge {pops : CliProtocolModelOps} {st : PqParty}
    (hst : FreshBobSt st) {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hparse : pksmParse body = some pm) (hpk : pkToE? pm = some m)
    (hm_id : m.idPub = Witnesses.aliceIdPub) (hm_reg : m.regId = 1111#32)
    (hm_spk : m.spkId = 7#32) (hm_kpk : m.kpkId = 9#32)
    (hmv_inner : pm.message.messageVersion = 4#8)
    (hopk_st : ∀ j, m.opkId = some j → List.lookup j st.oneTime = some (some opk3Priv))
    (hops_ok : FreshBobOpsOk pops)
    (hop_bobPre : pops.bobPre bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      (8#8 :: m.kyberCt.toList) (m.opkId.map fun _ => bobOpkKp0))
    {bobSd : ProtoSessionData}
    (hbob_eq : (pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
      kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
      (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0).map mkBobSd = .ok bobSd)
    (hbob_parts : SessionDataParts bobSd ∧
      TopStateTight realCrypto.F realPqxdhPrims.K bobSd.pqRatchetState ∧
      bobSd.sessionVersion = 4#32 ∧ bobSd.receiverChains = [])
    (hspqr_term : ∀ selfS tr, pops.trExtract bobSd selfS = .ok tr →
      pops.spqrRecvTerminates tr.pqrState pm.message.pqRatchet)
    (hcmk_hit : ∀ selfS tr, pops.trExtract bobSd selfS = .ok tr →
      ∀ ck mt, (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption =
          some (some ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt tr.ratchet)
    (hcmk_step : ∀ selfS tr, pops.trExtract bobSd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey pm.message.senderRatchetKey).toOption = some none →
      ∀ rs1 ck mt, evalDhRatchetStep pops tr.ratchet pm.message.senderRatchetKey
          (keyToBytes32 rc) = some (rs1, ck) →
        pops.consumeMkDom pm.message.senderRatchetKey ck pm.message.counter mt rs1)
    (hpost : ∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd pm.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (hrmStackMax pops recvMutStoresSpqrOps)
    let tryRes := evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops
      bobSd pm.message .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32) (keyToBytes32 rc)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    (match tryRes with
     | .err =>
       cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
         (keyToBytes32 rc) (wirePrekey :: body) = .exited 1 [] (filesOf inp.files)
     | .ok (pt, sd'') =>
       ∃ serBs, sessEnc [] (some sd'') = some serBs ∧
         cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
           (keyToBytes32 rc) (wirePrekey :: body) =
           .exited 0 pt (fsView { fs0 with
             entries := commitStoresEntries fs0.entries
               { identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)]
                 kyberLastResort := [(decimalBytes 9 ++ baseKeysSuffixBytes,
                   leBytes32 7#32 ++ pm.baseKey.serialize)]
                 oneTime := match m.opkId with
                   | some j => [(decimalBytes j.toNat, [])]
                   | none => []
                 sessions := [(addressTextBytes aliceAddrName aliceAddrDev, serBs)] } }) ∧
         (fsView { fs0 with
           entries := commitStoresEntries fs0.entries
             { identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)]
               kyberLastResort := [(decimalBytes 9 ++ baseKeysSuffixBytes,
                 leBytes32 7#32 ++ pm.baseKey.serialize)]
               oneTime := match m.opkId with
                 | some j => [(decimalBytes j.toNat, [])]
                 | none => []
               sessions := [(addressTextBytes aliceAddrName aliceAddrDev, serBs)] } })
           (sessionFile (partyAddress .A)) = some serBs
     | .panic => True) := by
  intro inp fs0 hops tryRes
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hst.hdom
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      st (wirePrekey :: body) rc :=
    (pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: body) rc).symm
  have hother : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other = partyAddress .A := by
    rw [hst.hparty]; rfl
  have hme_addr : addrOfParty (partyAddress .A) (partyAddress .B) st.party = partyAddress .B := by
    rw [hst.hparty]; rfl
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ := pkToE?_inv hpk
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
  obtain ⟨hfs_own, hfs_idKp, hfs_reg, hfs_peer0, hfs_spk, hfs_kpk, hds_sess⟩ :=
    pqRecv_bobFs_basic hst.hparty hst.hme hst.hdom hst.hspk hst.hkot hst.hklr body rc
  have hfs_peer : evalPeerIdentity fs0.entries [] aliceAddrName = some none := hst.hpeer ▸ hfs_peer0
  obtain ⟨hdvr_addr, hdvr_s, hdvr_p, hdvr_id, hdvr_reg, hdvr_spk, hdvr_opk, hdvr_kpk⟩ :=
    pqRecv_bobFs_valid hst.hparty hst.hdom body rc
  have hst_ev := storesEval_pqInputsFor hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload_none : evalLoadSession recvMutStoresSpqrOps.sessDec fs0.entries []
      aliceAddrName aliceAddrDev = some none := by
    change evalLoadSession cliStoresSpqrOps.sessDec _ [] _ _ = _
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother, aliceAddrName, aliceAddrDev]
    simpa [hst.hsess, hother] using hload
  have hfs_opk : ∀ j, m.opkId = some j →
      evalGetPreKey fs0.entries [] j =
      some ⟨⟨j, djbKey (keyPairOf realCrypto opk3Priv).publicKey.bytes, opk3Priv.toList⟩⟩ := by
    intro j hj; dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]
    have h1 := hst_ev.2.2.2.2.2.1 j; rw [hopk_st j hj] at h1; exact h1
  obtain ⟨bobSd0, hbob_sd0, hmk_bobSd⟩ : ∃ bobSd0,
      pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
        kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
        (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0 = .ok bobSd0 ∧
      mkBobSd bobSd0 = bobSd := by
    cases hb : pops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨m.baseKey⟩
        kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
        (m.opkId.map fun _ => bobOpkKp0) false bobSpkKp0 with
    | error _ => rw [hb] at hbob_eq; cases hbob_eq
    | ok sd0 => rw [hb] at hbob_eq; injection hbob_eq with h'; exact ⟨sd0, rfl, h'⟩
  have hproc_eq : handshakeProcessPrekeyEval pops fs0.entries pm aliceAddrName
      bobAddrName [] [] [] [] [] [] none = some ([], bobSd, some (9#32, 7#32), m.opkId) := by
    have hself_f : isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName = false :=
      isSameAccountBool_validPair hpair .B bobIk0 aliceIk0
    unfold handshakeProcessPrekeyEval
    rw [hfs_peer]; dsimp only; rw [hops_ok.pm, hlaws.promoteMatch_none]; dsimp only
    rw [hmv4]; simp only [show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hspk_eq, hm_spk, hfs_spk]; dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [curveKeyPairDecode_keyPairOf]; dsimp only
    rw [hkyb_eq, hm_kpk]; dsimp only; rw [hfs_kpk]; dsimp only; rw [kemKeyPairOpt_kyberKey]; dsimp only
    rw [hopk_eq]
    have hfinish : ∀ (opkVal : Option KeyPair), opkVal = m.opkId.map (fun _ => bobOpkKp0) →
        (match evalGetIdentityKeyPair fs0.entries [] with
         | none => none
         | some (ourIk, ourIdSk) =>
           match pops.bobEval ourIk ourIdSk (keyPairOf realCrypto spk7Priv) pm.identityKey
               pm.baseKey kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList) opkVal
               (isSameAccountBool ourIk bobAddrName pm.identityKey aliceAddrName)
               (keyPairOf realCrypto spk7Priv) with
           | .error _ => none
           | .ok sd0 =>
             match evalGetLocalRegId fs0.entries [] with
             | none => none
             | some localRegId =>
               some (pops.promotePrev [] none,
                 { sd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := localRegId },
                 some (9#32, 7#32), m.opkId)) =
        some ([], bobSd, some (9#32, 7#32), m.opkId) := by
      intro opkVal hopkVal; rw [hopkVal, hfs_idKp]; dsimp only; rw [hik_eq, hm_id, hbk_eq, hreg_eq, hm_reg]
      change (match pops.bobEval bobIk0 bobIdSk0 (keyPairOf realCrypto spk7Priv) aliceIk0
          ⟨m.baseKey⟩ kpk9.pub.toList kpk9.sec.toList (8#8 :: m.kyberCt.toList)
          (m.opkId.map fun _ => bobOpkKp0) (isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName)
          (keyPairOf realCrypto spk7Priv) with | .error _ => none | .ok _ => _) = _
      rw [hself_f, RecvMutPure.keyPairOf_spk7Priv, hbob_sd0]; dsimp only
      rw [hfs_reg]; dsimp only; rw [hops_ok.pp, hlaws.promotePrev_nil_none, ← hmk_bobSd]; rfl
    cases hm_opk : m.opkId with
    | none => dsimp only; rw [← hm_opk]; exact hfinish none (by rw [hm_opk]; rfl)
    | some j =>
      dsimp only; rw [hfs_opk j hm_opk]; dsimp only
      rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_opk3Priv]
      dsimp only [Except.toOption, Option.map]
      rw [← hm_opk]; exact hfinish (some bobOpkKp0) (by rw [hm_opk]; rfl)
  have hready := sessionTargetReady_and_post_of_parts_noExcuse bobSd rc hbob_parts.1
    hcap hparse hops_ok (trExtract_inv_of_bobParts hops_ok.trEx hbob_parts.2.1 hbob_parts.2.2.2)
    hspqr_term hcmk_hit hcmk_step hpost
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps
      fs0.entries pm aliceAddrName aliceAddrDev bobAddrName bobAddrDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) := by
    have hcap_val : stdinCapBytes = 1048576 := rfl
    simp only [List.length_cons] at hcap
    refine ⟨by decide, by decide,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      by omega, by omega, by rw [hser]; omega, by rw [hser]; unfold MAX_MALLOC_REQ; omega,
      by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
      fun kp hkp => ⟨by have := hkp_lt kp hkp; omega,
        by have := hkp_lt kp hkp; unfold MAX_MALLOC_REQ; omega⟩,
      hdvr_s, hdvr_p, hdvr_id, hdvr_reg, (hdvr_spk pm.signedPreKeyId).1, (hdvr_spk pm.signedPreKeyId).2,
      fun opkId _ => hdvr_opk opkId, fun kp _ => hdvr_kpk kp.preKeyId,
      by decide, by decide, by decide, by decide, by decide, hds_sess, ?_, ?_, Or.inr ?_, ?_⟩
    · intro _ _ hls; rw [hload_none] at hls; cases hls
    · intro curr hcurr
      have hc_none : curr = none := by
        rcases hcurr with ⟨_, rfl⟩ | ⟨_, hls⟩
        · rfl
        · rw [hload_none] at hls; cases hls
      subst hc_none
      refine ⟨by rw [hops_ok.pmb]; exact hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
        fun matched prev' curr' hpm => by
          rw [hops_ok.pm, hlaws.promoteMatch_none] at hpm
          injection hpm with h'; rcases Prod.mk.inj h' with ⟨rfl, h''⟩
          rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
          exact ⟨rfl, nofun, fun _ => ⟨by rw [hops_ok.arch]; exact hlaws.archiveCurrBounded_none,
            by rw [hops_ok.pp, hlaws.promotePrev_nil_none]; decide,
            by rw [hops_ok.pp, hlaws.promotePrev_nil_none]; nofun⟩⟩,
        fun prevFinal sd kyberUsedOpt opkUsedOpt hpr => by
          rw [hproc_eq] at hpr; injection hpr with h'
          rcases Prod.mk.inj h' with ⟨rfl, h''⟩; rcases Prod.mk.inj h'' with ⟨rfl, _⟩
          exact ⟨hready.1, fun pt sd'' hev =>
            hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun (hready.2 pt sd'' hev),
            Or.inl rfl⟩⟩
    · intro kp kpkRec kpkPub kpkSec hkp hkRec hkOpt
      rw [hkyb_eq, hm_kpk] at hkp; injection hkp with hkp'; subst hkp'
      rw [hfs_kpk] at hkRec; injection hkRec with hr'; subst hr'
      rw [kemKeyPairOpt_kyberKey] at hkOpt
      injection hkOpt with hk'; rcases Prod.mk.inj hk' with ⟨_, rfl⟩
      exact kyber1024DecapsTerminates_compSk
    · intro ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp
        hid hspkE hkp hkRec hkOpt hopkE
      rw [hfs_idKp] at hid; injection hid with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rcases hspkE with ⟨spkRec, hsRec, hsDec⟩
      rw [hspk_eq, hm_spk, hfs_spk] at hsRec; injection hsRec with hs'; subst hs'
      rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_spk7Priv] at hsDec
      injection hsDec with hkpS; subst hkpS
      rw [hkyb_eq, hm_kpk] at hkp; injection hkp with hkp'; subst hkp'
      have hopk_eq' : ourOpkKp = m.opkId.map fun _ => bobOpkKp0 := by
        rcases hopkE with ⟨hn, rfl⟩ | ⟨opkId, opkRec, kp0, hs, hget, hdec, rfl⟩
        · rw [hopk_eq] at hn; rw [hn]; rfl
        · rw [hopk_eq] at hs; rw [hfs_opk opkId hs] at hget; injection hget with ho'; subst ho'
          rw [curveKeyPairDecode_keyPairOf, RecvMutPure.keyPairOf_opk3Priv] at hdec
          injection hdec with hkp0; subst hkp0; rw [hs]; rfl
      rw [hopk_eq', hik_eq, hm_id, hbk_eq]; exact hop_bobPre
  have hmk_kyb : markKyberUsed st m =
      some { st with kyberLastResort := st.kyberLastResort.map fun (i, k, seen) =>
        if i = 9#32 then (i, k, seen ++ [(m.spkId, m.baseKey)]) else (i, k, seen) } := by
    unfold markKyberUsed; rw [hm_kpk, hst.hkot, hst.hklr]; simp
  have heval_pk : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops
      recvMutStoresSpqrOps fs0.entries pm aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 rc) =
      match tryRes with
      | .panic => .panic | .err => .err
      | .ok (pt, sd'') =>
        match sessEnc [] (some sd'') with
        | none => .err
        | some serBs =>
          .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)], [],
            [(decimalBytes 9 ++ baseKeysSuffixBytes, leBytes32 7#32 ++ pm.baseKey.serialize)],
            (match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []),
            [(addressTextBytes aliceAddrName aliceAddrDev, serBs)]) := by
    unfold handshakeDecPrekeyEval; rw [hload_none]; dsimp only; rw [hproc_eq]; dsimp only
    have hver_eq : ((if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) !=
        pm.message.messageVersion.zeroExtend 32) = false := by
      rw [hbob_parts.2.2.1, hmv_inner]; decide
    rw [hver_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match tryRes with | .panic => HrmEval.panic | .err => .err | .ok (pt, sd'') => _) = _
    cases htr : tryRes with
    | panic => rfl
    | err => rfl
    | ok res =>
      rcases res with ⟨pt, sd''⟩; dsimp only
      have hk_mark := pqRecv_markKyberUsed_ok hst.hparty hst.hdom hst.hkot hst.hklr
        body rc pm.baseKey (by decide) (by decide) (by simp [baseKeysBytes, hasChunk37])
      simp only [baseKeysBytes, List.map_nil, List.flatten_nil, List.nil_append] at hk_mark
      rw [hk_mark]; simp only [↓reduceIte]; rw [hik_eq, hm_id]
      have hopk_del : (match m.opkId with
          | none => [] | some opkId => dirUpsert [] (decimalBytes opkId.toNat) []) =
          (match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []) := by
        cases m.opkId <;> rfl
      change (match sessEnc [] (some sd'') with
        | none => HrmEval.err
        | some serBs => HrmEval.ok (pt, [], dirUpsert [] aliceAddrName aliceIk0.publicKey.serialize,
            [], [(decimalBytes 9 ++ baseKeysSuffixBytes, leBytes32 7#32 ++ pm.baseKey.serialize)],
            (match m.opkId with | none => [] | some opkId => dirUpsert [] (decimalBytes opkId.toNat) []),
            dirUpsert [] (addressTextBytes aliceAddrName aliceAddrDev) serBs)) = _
      cases sessEnc [] (some sd'') with
      | none => rfl
      | some serBs => dsimp only; rw [hopk_del]; rfl
  have hser_of_ok : ∀ pt sd'', tryRes = .ok (pt, sd'') →
      ∃ serBs, sessEnc [] (some sd'') = some serBs ∧ serBs.length ≤ FS_SAFE_MAX_FILESIZE := by
    intro pt sd'' hok
    have hsb := hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun (hready.2 pt sd'' hok)
    exact ⟨_, rfl, Nat.le_trans hsb.2.2.2.1 (by
      unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP FS_SAFE_MAX_FILESIZE; decide)⟩
  have hkyb_ch := kyberCommitChannel_kpk9 hst.hkot hst.hklr hm_kpk hm_spk hbk_eq
  have hcommit_of : ∀ (serBs : List (BitVec 8)), serBs.length ≤ FS_SAFE_MAX_FILESIZE → _ :=
    fun serBs hser_le => commit_prekey_recv_fsView_for (W := realPEParams)
      (aA := partyAddress .A) (aB := partyAddress .B) (st := st)
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) (m := m) (idA := aliceIk0)
      (x' := responderRecordExtras st.me m)
      (g' := ⟨.B, SessionState.new 4#8 bobIk0 aliceIk0 0#256 [], 1, [1]⟩)
      (serBs := serBs) hpair hdom' hmk_kyb hkyb_ch
      (fun j hj => ⟨opk3Priv, hopk_st j hj⟩) hser_le
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops fs0.entries aliceAddrName bobAddrName
    aliceAddrDev bobAddrDev body (keyToBytes32 rc) hfs_own
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    (.recv (partyAddress .A)) (partyAddress .A) fs0 (keyToBytes32 rc) (wirePrekey :: body)
    (validCliAddress_of_pair hpair .A) rfl (by simp [keyToBytes32]; decide)
    (by dsimp only [cmdWithinStdinCap]; exact decide_eq_true hcap) (by simp [cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]
        change cliRunDom hops fs0.entries (.recv aliceAddrName aliceAddrDev) {} (3#8 :: body) (keyToBytes32 rc)
        rw [hdom3, hparse]; exact ⟨hdvr_addr, fun pm' hpm' => Option.some.inj hpm' ▸ hdom_pk⟩)
    (by intro st' out hok
        dsimp only [cmdToCallVal, cmdEffInput, wirePrekey] at hok
        change cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {} (3#8 :: body) (keyToBytes32 rc) = _ at hok
        rw [hev3, hparse] at hok; dsimp only [hops, recvPrekeyOnlyHrmOps] at hok; rw [heval_pk] at hok
        cases htr : tryRes with
        | panic => rw [htr] at hok; cases hok
        | err => rw [htr] at hok; cases hok
        | ok res =>
          rcases res with ⟨pt, sd''⟩
          obtain ⟨serBs, hser_eq, hser_le⟩ := hser_of_ok pt sd'' htr
          rw [htr] at hok; dsimp only at hok; rw [hser_eq] at hok
          injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
          have hcv := (hcommit_of serBs hser_le).1
          rw [hother] at hcv; dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]; exact hcv)
  refine ⟨hpre, ?_⟩
  have hev' : cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      match (match tryRes with
        | .panic => HrmEval.panic | .err => .err
        | .ok (pt, sd'') =>
          match sessEnc [] (some sd'') with
          | none => .err
          | some serBs =>
            .ok (({ identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
                    kyberLastResort := [(decimalBytes 9 ++ baseKeysSuffixBytes, leBytes32 7#32 ++ pm.baseKey.serialize)],
                    oneTime := match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => [],
                    sessions := [(addressTextBytes aliceAddrName aliceAddrDev, serBs)] } : StoresState), pt)) with
      | .panic => Outcome.aborted | .err => .exited 1 [] (fsView fs0)
      | .ok (st', out) => .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
    rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]
    change (match cliRunEval hops fs0.entries (.recv aliceAddrName aliceAddrDev) {} (3#8 :: body) (keyToBytes32 rc) with
      | .panic => Outcome.aborted | .err => .exited 1 [] (fsView fs0)
      | .ok (st', out) => .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' })) = _
    rw [hev3, hparse]; dsimp only [hops, recvPrekeyOnlyHrmOps]; rw [heval_pk]
    cases tryRes with
    | panic => rfl | err => rfl
    | ok res => rcases res with ⟨pt, sd''⟩; dsimp only; cases sessEnc [] (some sd'') <;> rfl
  cases htr : tryRes with
  | panic => trivial
  | err => rw [hev', htr]; dsimp only [fs0]; rw [fsView_initFsState]; rfl
  | ok res =>
    rcases res with ⟨pt, sd''⟩
    obtain ⟨serBs, hser_eq, hser_le⟩ := hser_of_ok pt sd'' htr
    refine ⟨serBs, hser_eq, ?_, ?_⟩
    · rw [hev', htr]; dsimp only; rw [hser_eq]
    · have hfv := (hcommit_of serBs hser_le).2.1
      rw [hother] at hfv; dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor; rw [hother]; exact hfv

/-! ## 5. Certified Concrete `SpqrRecvNoHdrDom` Witnesses (`decide +kernel`) -/

noncomputable def bobSpqrOk
    (acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (ek : PublicKey) (opk : Option KeyPair) (pq : List (BitVec 8)) : Bool :=
  match evalBobFast acc ek
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0) opk with
  | .ok sd => spqrRecvNoHdrDomBool sd.pqRatchetState pq
  | .error _ => false

theorem bug03_spqrRecvNoHdrDom_bool :
    bobSpqrOk (pqxdhPatchAcceptEvalFast true false) ⟨Witnesses.highBitBaseKey0⟩ none
      highBitPksm.message.pqRatchet = true := by decide +kernel

theorem smallSubgroup_spqrRecvNoHdrDom_bool :
    bobSpqrOk smallSubgroupAcceptEvalFast ⟨Witnesses.highBitBaseKey0⟩ none
      highBitPksm.message.pqRatchet = true := by decide +kernel

theorem bug31_spqrRecvNoHdrDom_bool :
    bobSpqrOk (pqxdhPatchAcceptEvalFast false true) ⟨Witnesses.baseKey0⟩ (some bobOpkKp0)
      cleanPksmOpk0.message.pqRatchet = true := by decide +kernel

theorem bug02_spqrRecvNoHdrDom_bool :
    bobSpqrOk bug02AcceptEvalFast ⟨Witnesses.baseKey0⟩ none
      cleanPksm0.message.pqRatchet = true := by decide +kernel

theorem cleanMsg0_spqrRecvNoHdrDom_bool :
    bobSpqrOk pqxdhAcceptEvalFast ⟨Witnesses.baseKey0⟩ none
      cleanPksm0.message.pqRatchet = true := by decide +kernel

theorem cleanMsgOpk0_spqrRecvNoHdrDom_bool :
    bobSpqrOk pqxdhAcceptEvalFast ⟨Witnesses.baseKey0⟩ (some bobOpkKp0)
      cleanPksmOpk0.message.pqRatchet = true := by decide +kernel

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
