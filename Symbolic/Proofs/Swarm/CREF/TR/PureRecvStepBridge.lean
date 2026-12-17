/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
public import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeIdInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DY.Actions.ProtocolEvent
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep -- shake: keep
import Symbolic.Proofs.Swarm.SharedHelpers

/-!
# Ghost-Free SPQR, Ratchet-Key-Swap, and Singleton `PureTRRecordStateInv` Step Bridges

Consolidates authentic MAC / SPQR provenance (`honest_encrypt_mac_pqRatchet_prov_or_keysKnown_tr`),
ratchet-key-swap SPQR receive step bridging (`spqrRecv_step_bridge_ratchetDH_rkSwap_nw_pure`),
and shared DH-ratchet receive step bridging (`pureRatchetDH_step_core`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (computeMac hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 lit)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

private def TruncInputValidTRPqProv (T : ExecTrace) (inp : DY.Bytes) : Prop :=
  inp.AttackerKnows T ∨
  ∃ (pqSalt seed myIk peerIk a : DY.Bytes) (ns pn : UInt32) (m : DY.Bytes)
    (me : Participant) (stH t_c coinsLen : Nat) (st_s : TRState),
    TRStoredAt T me st_s stH ∧
    inp = hmac (trMsgKeys pqSalt seed).macKey (Concat.concat myIk (Concat.concat peerIk
      (trHonestWireMsg (dhPk a) ns pn
        (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m)
        (({ st := st_s.spqr, coins := randTerm t_c coinsLen } :
          DY.Spqr.SendMsg.SubF DY.Bytes).pack))))

private abbrev truncSafeGenSpec : SafeSpec where
  PTrunc := TruncInputValidTRPqProv
  trunc_mono hle h := h.imp (DY.Bytes.AttackerKnows_le _ _ _ hle) fun
    ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, me, stH, t_c, coinsLen, st_s, hst, heq⟩ =>
      ⟨pqSalt, seed, myIk, peerIk, a, ns, pn, m, me, stH, t_c, coinsLen, st_s, hst.mono hle, heq⟩
  trunc_ak hm := .inl hm

private theorem truncPqReachSpec : SafeReachSpec truncSafeGenSpec :=
  SafeReachSpec.ofTrueKdf (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun {tr tr3 tr6 tr7 me stateIdx coinsLen st pqSalt m coins wire mac}
        _ hst hle03 hle36 hle67 _ _ hwire hmac hcoins => by
      have hle07 : tr ≤ tr7 := Trace.le_trans _ _ _ hle03 (Trace.le_trans _ _ _ hle36 hle67)
      rw [hmac, hwire, hcoins]
      exact .trunc8 (.inr ⟨pqSalt, _, st.myIk, st.peerIk, st.dhs, st.ns, st.pn, m,
        me, stateIdx, tr.length + 1, coinsLen, st, hst.mono hle07, rfl⟩))

unseal DY.Bytes in
private theorem spqrEmptyMsg_sendMsg_false (st coins : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg
      (({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) = false := by
  dsimp only [DY.Spqr.spqrEmptyMsg, DY.Literal.bytesToLiteral,
    DY.Literal.CanMkLiteral.bytesToLiteral]
  rw [DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
    ({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes)]

/-- For any reachable composed trace `runTraceMoves r₀ ms`, an attacker-known term `t'` parsing
with `msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey peerIk myIk msg'.wire` either carries
an honest `SendMsg.SubF.pack` ciphertext from an available state `st_s`, or has all three message
keys of `trMsgKeys pqSalt mkSeed` in `AttackerKnows`. -/
theorem honest_encrypt_mac_pqRatchet_prov_or_keysKnown_tr
    {r₀ : ProtocolSetup} {ms : List Move} (hT : (runTraceMoves r₀ ms).Reachable reachability)
    {t' pqSalt mkSeed peerIk myIk : DY.Bytes} {msg' : TRSignalMsg}
    (ht'_ak : t'.AttackerKnows (runTraceMoves r₀ ms))
    (hparse' : parseTrSignalMsg t' = some msg')
    (hmac' : msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey peerIk myIk msg'.wire) :
    (∃ (st_s : TRState) (t_c coinsLen : Nat),
      st_s ∈ availableStates r₀ (runTraceMoves r₀ ms) ∧ msg'.pqRatchet =
        ({ st := st_s.spqr, coins := randTerm t_c coinsLen } :
          DY.Spqr.SendMsg.SubF DY.Bytes).pack ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false) ∨
    (((trMsgKeys pqSalt mkSeed).cipherKey).AttackerKnows (runTraceMoves r₀ ms) ∧
     ((trMsgKeys pqSalt mkSeed).macKey).AttackerKnows (runTraceMoves r₀ ms) ∧
     ((trMsgKeys pqSalt mkSeed).iv).AttackerKnows (runTraceMoves r₀ ms)) := by
  let T := runTraceMoves r₀ ms
  obtain ⟨x₀, hsplit, _, hpack, _, _, hpq_eq⟩ := parseTrSignalMsg_unpack hparse'
  have hsp_ak := Concat.attacker_knows_split t' (t'.length - Trunc.trunc8Length) T ht'_ak
  rw [hsplit] at hsp_ak
  have hmac_safe := safeTerm_of_attackerKnows_reachable truncPqReachSpec hT hsp_ak.2
  rw [hmac'] at hmac_safe
  unfold computeMac at hmac_safe
  rcases (safeTerm_trunc8_iff _).mp hmac_safe with
    hinp_ak | ⟨pqSalt', seed', myIk', peerIk', a, ns, pn, m, me, stH, t_c, coinsLen, st_s,
      hst_at, hinp_eq⟩
  · right
    rcases kdfInputValidTR_of_attackerKnows_reachable hT hinp_ak with
      ⟨hmackey_ak, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
    · rcases kdfInputValidTR_of_attackerKnows_reachable hT hmackey_ak with
        ⟨hprk_ak, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
      · have hinfo_ak : (lit "WhisperMessageKeys").AttackerKnows T :=
          Literal.attacker_knows_literalToBytes _ T
        have hlit := fun b => Literal.attacker_knows_literalToBytes b T
        refine ⟨KdfExtract.attacker_knows_kdfExtract _ _ T hprk_ak
            (Concat.attacker_knows_concat _ _ T hinfo_ak (hlit _)), hmackey_ak,
          KdfExtract.attacker_knows_kdfExtract _ _ T hprk_ak
            (Concat.attacker_knows_concat _ _ T hmackey_ak
              (Concat.attacker_knows_concat _ _ T hinfo_ak (hlit _)))⟩
      · exact False.elim (concat_ne_literal _ _ _ h01)
      · exact False.elim (concat_ne_literal _ _ _ h02)
      · exact False.elim (concat_ne_literal _ _ _ (concat_inj hwr1).2)
      · exact False.elim hwr2.ne_whisperMessageKeys
    · exact False.elim (concat_ne_literal _ _ _ h01)
    · exact False.elim (concat_ne_literal _ _ _ h02)
    · exact False.elim (concat_ne_literal _ _ _ (concat_inj hwr1).2)
    · rw [hpack] at hwr2
      exact False.elim hwr2.ne_trWireMsg
  · left
    have hwire_honest := (concat_inj (concat_inj (kdfExtract_inj hinp_eq).2).2).2
    have hpq_eq' : msg'.pqRatchet =
        ({ st := st_s.spqr, coins := randTerm t_c coinsLen } :
          DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
      hpq_eq.trans (congrArg TrWire.TrWireMsg.SubF.pqRatchet
        (trWireMsg_pack_inj (hpack.symm.trans hwire_honest)))
    exact ⟨st_s, t_c, coinsLen, mem_availableStates_of_trStateStoredAt r₀ ms hst_at,
      hpq_eq', by rw [hpq_eq']; exact spqrEmptyMsg_sendMsg_false _ _⟩

end Symbolic.Swarm.CREF.TR

namespace Symbolic.Swarm.CREF.CliPure.TR.G1
open Symbolic.Swarm.CREF.TR (StateRel sessionOf serializedKey)
open Symbolic.Swarm.CREF.TR.Pure
open CryptoGames.Ratchet (clampScalar)
cref_open
open DY DY.Literal DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.Refinement (x25519AgreementSymbol ExternCryptoLawsHold)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (consumeMessageKey_eq_some_iff_tr
  receiverChains_of_stateRel_tr agreement_gamma_x25519Key_tr)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (SpqrSem gamma_kdfExtract_tr)

theorem knows_litOf (bs : HwBytes) (tr : ExecTrace) : (litOf bs).AttackerKnows tr :=
  Literal.attacker_knows_literalToBytes _ _

theorem length_gamma_hmac_tr (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (k m : DY.Bytes) :
    (gamma interpretation S g (DY.Libsignal.TripleRatchet.hmac k m)).length = 32 := by
  change (gamma interpretation S g (DY.KdfExtract.kdfExtract k m)).length = 32
  rw [gamma_kdfExtract_tr]; exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _

theorem findRecvChain_eq_none_of_dhRatchetStep_rkSwap
    (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    {st : TRState} {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    {their : PublicKey} {rk_c : DY.Bytes} {msg₀ : TRSignalMsg}
    (hrel : StateRel interpretation S g st (sessionToRecordRec s))
    (_hCkLens : ∀ c ∈ st.recv, (gamma interpretation S g c.chainKey).length = 32)
    (hFindNone : (ratchetStateOf s.state).findReceiverChainKey their = .ok none)
    (hTheir₀ : their = ⟨vec32 (gamma interpretation S g msg₀.ratchetKey)⟩)
    (hγ_rk_c : gamma interpretation S g rk_c = gamma interpretation S g msg₀.ratchetKey) :
    findRecvChain st.recv rk_c = none ∧
    (∀ rc ∈ (ratchetStateOf s.state).receiverChains, rc.senderRatchetKey ≠ their) := by
  have hci := findReceiverChainKey_ok_none (ratchetStateOf s.state) their hFindNone
  have hNoRc : ∀ rc ∈ (ratchetStateOf s.state).receiverChains, rc.senderRatchetKey ≠ their := by
    intro rc hMem hEq; unfold RatchetState.findReceiverChainIndex at hci
    have hFalse := List.findIdx?_eq_none_iff.mp hci rc hMem; simp [hEq] at hFalse
  refine ⟨?_, hNoRc⟩
  unfold findRecvChain; rw [List.find?_eq_none]; intro c hc
  simp only [beq_iff_eq]; intro hRkEq
  have hmap := congrArg (List.map ChainRec.senderRatchetKey) (receiverChains_of_stateRel_tr hrel)
  simp only [sessionOf, List.map_map, Function.comp_def, recChainOfErased, eraseRecvChain,
    PublicKey.serialize, CryptoGames.LibsignalSession.djbType, serializedKey, ecKey] at hmap
  have hmem : (0x05#8 :: gamma interpretation S g c.ratchetKey) ∈
      List.map (fun c => 0x05#8 :: gamma interpretation S g c.ratchetKey) st.recv :=
    List.mem_map_of_mem hc
  rw [← hmap] at hmem; obtain ⟨rc, hrcMem, hrcEq⟩ := List.mem_map.mp hmem
  have hSrk := (publicKey_eq_vec32_of_toList_eq (List.cons.inj hrcEq).2).1
  exact hNoRc rc hrcMem (by rw [hSrk, hRkEq, hγ_rk_c, hTheir₀])

theorem x25519LowOrder_false_of_dhRatchetStep_rkSwap
    (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (hEq : ExternCryptoLawsHold interpretation)
    (E D : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block := fun _ b => b)
    {their : PublicKey} {coins : BitVec 256} {rk_c : DY.Bytes} {msg₀ : TRSignalMsg}
    (hTheir₀ : their = ⟨vec32 (gamma interpretation S g msg₀.ratchetKey)⟩)
    (hPkLen₀ : (gamma interpretation S g msg₀.ratchetKey).length = 32)
    (hγ_rk_c : gamma interpretation S g rk_c = gamma interpretation S g msg₀.ratchetKey)
    {r0 r1 : RatchetState} {ck : ChainKey} (hDh :
      Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation E D) their coins) r0 =
        (.ok ck, r1)) :
    x25519LowOrder rk_c = false := by
  have hTheir : their.bytes.toList = gamma interpretation S g rk_c := by
    rw [hTheir₀, hγ_rk_c]
    exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hPkLen₀
  obtain ⟨sc, _, _, _, _, hrc1, _, _⟩ := dhRatchetStep_ok_inv hDh
  unfold x25519LowOrder
  rcases hb : DY.Literal.bytesToLiteral (DY.X25519.normalizeX25519Key rk_c) with _ | b
  · rfl
  · dsimp only
    cases hlow : DY.X25519.isLowOrderKey (b.data.toList.map (·.toNat))
    · rfl
    · exfalso
      have hlit := DY.Literal.literalToBytes_bytesToLiteral (DY.X25519.normalizeX25519Key rk_c)
      rw [hb] at hlit
      have hγ_key : gamma interpretation S g (DY.X25519.normalizeX25519Key rk_c) = ofByteArray b := by
        rw [hlit]; exact Symbolic.Swarm.CREF.TR.gamma_lit interpretation S g b
      have hlen_of : (ofByteArray b).length = 32 := by
        unfold DY.X25519.isLowOrderKey at hlow; simp only [Bool.and_eq_true] at hlow
        unfold ofByteArray; rw [List.length_map]; simpa [List.length_map] using beq_iff_eq.mp hlow.1
      have hlow_of : DY.X25519.isLowOrderKey ((ofByteArray b).map BitVec.toNat) = true := by
        unfold ofByteArray; rw [List.map_map]; exact hlow
      have hsec_len := (clampScalar sc.ratchetKey.privateKey.bytes).toList_length
      have hz0 := (hEq.x25519_agreement_zero_iff_low_order
        (clampScalar sc.ratchetKey.privateKey.bytes).toList (ofByteArray b)
        hsec_len hlen_of).mpr hlow_of
      have hagr := agreement_gamma_x25519Key_tr interpretation S g hEq
        (clampScalar sc.ratchetKey.privateKey.bytes).toList rk_c
      rw [hγ_key, ← hTheir] at hagr
      have hlen := hEq.x25519_agreement_length
        (clampScalar sc.ratchetKey.privateKey.bytes).toList their.bytes.toList
      have hz' : ((cryptoOf' interpretation E D).X
          (clampScalar sc.ratchetKey.privateKey.bytes) their.bytes).toList =
          List.replicate 32 0#8 := by
        dsimp only [cryptoOf']
        rw [Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hlen, ← hagr]
        exact hz0
      unfold rootCreateChain CryptoGames.Ratchet.createChain at hrc1
      simp only [hz', ite_true] at hrc1; nomatch hrc1

theorem consumeMessageKey_trDhRatchetState_rkSwap_of_msg₀
    (st₀ : TRState) (msg₀ : TRSignalMsg) (rngIdx : Nat)
    (seed₀ : DY.Bytes) (c'₀ : RecvChain) (rk_c : DY.Bytes)
    (hcons₀ : consumeMessageKey (trDhRatchetState st₀ msg₀.ratchetKey rngIdx).2 msg₀.counter =
      some (seed₀, c'₀)) :
    let seed_c := (kdfCk (chainKeyAt (createChain st₀.rk rk_c st₀.dhs).2 msg₀.counter.toNat)).2
    let c'_c : RecvChain :=
      { ratchetKey := rk_c
        chainKey := (kdfCk (chainKeyAt (createChain st₀.rk rk_c st₀.dhs).2 msg₀.counter.toNat)).1
        index := msg₀.counter + 1, rIdx := st₀.rIdx + 2 }
    consumeMessageKey (trDhRatchetState st₀ rk_c rngIdx).2 msg₀.counter = some (seed_c, c'_c) ∧
    seed₀ = (kdfCk (chainKeyAt (createChain st₀.rk msg₀.ratchetKey st₀.dhs).2
      msg₀.counter.toNat)).2 ∧
    c'_c.ratchetKey = rk_c ∧ c'_c.rIdx = st₀.rIdx + 2 := by
  intro seed_c c'_c
  obtain ⟨h1, h2, h3, hseed₀_eq, _⟩ :=
    (consumeMessageKey_eq_some_iff_tr (trDhRatchetState st₀ msg₀.ratchetKey rngIdx).2
      msg₀.counter seed₀ c'₀).mp hcons₀
  exact ⟨(consumeMessageKey_eq_some_iff_tr (trDhRatchetState st₀ rk_c rngIdx).2
    msg₀.counter seed_c c'_c).mpr ⟨h1, h2, h3, rfl, rfl⟩, hseed₀_eq, rfl, rfl⟩

theorem ratchetKey_attackerKnows_of_parseTrSignalMsg_step
    {tr : ExecTrace} {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg) :
    msg.ratchetKey.AttackerKnows tr := by
  have hsp := Concat.attacker_knows_split t (t.length - Trunc.trunc8Length) tr ht
  unfold parseTrSignalMsg at hparse
  rcases hsplit : Concat.split t (t.length - Trunc.trunc8Length) with _ | ⟨w, m⟩
  · rw [hsplit] at hparse; cases hparse
  · rw [hsplit] at hsp hparse; dsimp only [Bind.bind, Option.bind] at hparse
    rcases hwf : DY.TrWire.trWireMsgFields? w with _ | x
    · rw [hwf] at hparse; cases hparse
    · rw [hwf] at hparse; injection hparse with hmsg; subst hmsg
      rw [DY.TrWire.trWireMsg_of_fields? hwf] at hsp
      exact (DY.TrWire.attacker_knows_trWireMsg_args x.version x.senderRatchetKey x.counter
        x.previousCounter x.ciphertext x.pqRatchet x.encodingVariation tr hsp.1).1

end Symbolic.Swarm.CREF.CliPure.TR.G1

namespace Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr SpqrSem at?_append_of_lt
  gamma_concat getLocalState_fst leValue_leBytes length_leBytes newRandoms_append_rnd p25519_lt
  p25519_pos runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst
  run_bind_snd uOf_leBytes uOf_lt
open Symbolic.Swarm.CREF.TR.G1 hiding gamma_kdfExtract_tr gamma_symEnc_tr

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.CliPure.TR.G1
open Symbolic.Swarm.CREF.TR.RecvRep hiding gamma_litOf
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (gamma_computeMac_congr_wire
  exists_forged_decrypt_rep_with_sendMsg spqrRecv_step_bridge_of_not_empty_pending)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (SpqrSem spqrSemOf gamma_symEnc_tr
  gamma_kdfExtract_tr gamma_trunc8_tr)

abbrev rec_eq_sessionToRecordRec_of_pureCanonical_Q :=
  @TR.RecvDecStep.rec_eq_sessionToRecordRec_of_canonical_Q

abbrev pqRatchetState_eq_gamma_pending_pure :=
  @TR.RecvDecStep.pqRatchetState_eq_gamma_pending

abbrev spqrRecv_step_bridge_of_not_empty_pending_pure :=
  @TR.RecvDecStep.spqrRecv_step_bridge_of_not_empty_pending

abbrev pureTRRecordStateInv_decTail_single :=
  @TR.RecvDecStep.a2b_trRecordStateInv_decTail_single

private theorem forged_rep_of_rkSwap_keysKnown_prov
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : SpqrSem} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} {b ptext : HwBytes} {parsed : SignalMessage}
    {who : List Participant} {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} {st₀ : TRState}
    {rk_c seed_c mkSeed k_own pqSalt : DY.Bytes}
    (hEq : ExternCryptoLawsHold interpretation)
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc) (hfit : SrHonestVer.SendsFit acc)
    (hHon : PqFromHonest (sentBodies acc) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hrk_c_kn : rk_c.AttackerKnows (runTraceMoves r₀ ms))
    (hγ_rk_c : gamma interpretation S g rk_c = gamma interpretation S g msg₀.ratchetKey)
    (hγ_seed_c : gamma interpretation S g seed_c = gamma interpretation S g mkSeed)
    (hpqSalt_gam : gamma interpretation S g pqSalt = gamma interpretation S g k_own)
    (hck_kn : (trMsgKeys pqSalt seed_c).cipherKey.AttackerKnows (runTraceMoves r₀ ms))
    (hmk_kn : (trMsgKeys pqSalt seed_c).macKey.AttackerKnows (runTraceMoves r₀ ms))
    (hiv_kn : (trMsgKeys pqSalt seed_c).iv.AttackerKnows (runTraceMoves r₀ ms))
    (hMacBytes : b.drop (b.length - 8) =
      gamma interpretation S g
        (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hPeerK : st₀.peerIk.AttackerKnows (runTraceMoves r₀ ms))
    (hMyK : st₀.myIk.AttackerKnows (runTraceMoves r₀ ms))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [parsed.ciphertext, gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (ptTerm : DY.Bytes),
      t' ∈ recvRepresentations interpretation r₀ S g ms b ∧
      t'.AttackerKnows (runTraceMoves r₀ ms) ∧ gamma interpretation S g t' = b ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = msg₀.version ∧
      msg'.ratchetKey = rk_c ∧ msg'.counter = msg₀.counter ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed_c).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed_c).cipherKey
        (trMsgKeys pqSalt seed_c).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g ptTerm = ptext ∧
      ∃ (st_s : TRState) (t_c coinsLen : Nat),
        st_s ∈ availableStates r₀ (runTraceMoves r₀ ms) ∧
        msg'.pqRatchet =
          ({ st := st_s.spqr, coins := randTerm t_c coinsLen } :
            DY.Spqr.SendMsg.SubF DY.Bytes).pack := by
  obtain ⟨hck_gam, hmk_gam, hiv_gam⟩ :=
    gamma_trMsgKeys_eq_of_gamma_eq interpretation S g hpqSalt_gam hγ_seed_c
  obtain ⟨hwire₀_take, _, _, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
  obtain ⟨_, hrk₀_gam, _, hctr₀_nat, hver₀_nat⟩ := htry₀ parsed hTryFrom
  have hck_len : (gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey).length = 32 :=
    length_gamma_hmac_tr interpretation S g _ _
  have hiv_len : ((gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16).length = 16 := by
    unfold trMsgKeys hkdfBlock3
    rw [List.length_take, length_gamma_hmac_tr interpretation S g _ _]
    decide
  have hct_gam : gamma interpretation S g
      (DY.SymEnc.symEnc (trMsgKeys pqSalt seed_c).cipherKey
        (trMsgKeys pqSalt seed_c).iv (litOf ptext)) = parsed.ciphertext := by
    rw [gamma_symEnc_tr, gamma_litOf, hck_gam, hiv_gam,
      hEq.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hDecOk, Option.getD_some]
  have hmac_gam : ∀ wire' : DY.Bytes, gamma interpretation S g wire' = b.take (b.length - 8) →
      gamma interpretation S g
        (computeMac (trMsgKeys pqSalt seed_c).macKey st₀.peerIk st₀.myIk wire') =
        b.drop (b.length - 8) := fun wire' hwire'_take => by
    rw [hMacBytes, gamma_computeMac_congr_wire interpretation S g _ _ _ wire' msg₀.wire
      (hwire'_take.trans hwire₀_take.symm)]
    unfold TripleRatchet.computeMac hmac
    rw [gamma_trunc8_tr, gamma_trunc8_tr, gamma_kdfExtract_tr, gamma_kdfExtract_tr, hmk_gam]
  obtain ⟨_, _, st_avail, ts, coinsLen, hpq_knows, hpq_gamma, hst_avail, rfl, rfl⟩ :=
    SrHonestVer.exists_honest_sendMsg_of_pqFromHonest_prov interpretation r₀ S g ms acc b parsed
      hmp hfit hHon hTryFrom
  obtain ⟨t', msg', ptTerm, ht'_rep, ht'_kn, ht'_gam, hparse', hver', hrk', hctr',
    hpq', hnot_empty, hmac', hdec', hpt_gam⟩ :=
    exists_forged_decrypt_rep_with_sendMsg interpretation r₀ S g ms b ptext parsed hTryFrom
      rk_c pqSalt seed_c st₀.peerIk st₀.myIk st_avail.spqr (randTerm (ts + 1) coinsLen)
      hrk_c_kn (hγ_rk_c.trans hrk₀_gam) hck_kn hiv_kn hmk_kn hPeerK hMyK
      hpq_knows hpq_gamma hct_gam hmac_gam
  exact ⟨t', msg', ptTerm, ht'_rep, ht'_kn, ht'_gam, hparse',
    UInt8.ext (hver'.trans hver₀_nat.symm), hrk', UInt32.ext (hctr'.trans hctr₀_nat.symm),
    hnot_empty, hmac', hdec', hpt_gam, st_avail, ts + 1, coinsLen, hst_avail, hpq'⟩

/-- Bridges a successful model SPQR receive step and DH ratchet decrypt under ratchet-key swap to
a DY representation at `rk_c` with honest SPQR send provenance. -/
theorem spqrRecv_step_bridge_ratchetDH_rkSwap_nw_pure
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (hS : S = spqrSemOf interpretation r₀)
    (g' : Ghost) (p : Participant) (stateIdx : Nat) (ms₁ : List Move)
    (acc_evs : List MachineEvent) (recBytes body ptext : HwBytes) (rec : RecordRec)
    (st₀ : TRState) (g_rw : RecvWireGhost) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (m : SignalMessage) (mkSeed k_own : DY.Bytes) (c'₀ : RecvChain)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt) {who : List Participant}
    (hmp' : MatchedPrefix interpretation r₀ S who g' ms₁ acc_evs)
    (hfit : SrHonestVer.SendsFit acc_evs)
    (hrecBytes : recBytes = recordBytes rec) (hrel : StateRel interpretation S g' st₀ rec)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀)
    (hcanon_q : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q recBytes g_rw.sess)
    (hpq : PqFromHonest (sentBodies acc_evs) body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion) (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hcons₀ : consumeMessageKey
      (trDhRatchetState st₀ msg₀.ratchetKey ((runTraceMoves r₀ ms₁).length + 2)).2 msg₀.counter =
      some (mkSeed, c'₀))
    (hMacBytes : body.drop (body.length - 8) =
      gamma interpretation S g'
        (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hPeerK : st₀.peerIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hMyK : st₀.myIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g' (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g' (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hDisj : (∃ rk_c : DY.Bytes,
        let seed_c := (kdfCk (chainKeyAt (createChain st₀.rk rk_c st₀.dhs).2 msg₀.counter.toNat)).2
        TermShapeId rk_c ∧
        rk_c.AttackerKnows (runTraceMoves r₀ ms₁) ∧
        gamma interpretation S g' rk_c = gamma interpretation S g' msg₀.ratchetKey ∧
        seed_c.AttackerKnows (runTraceMoves r₀ ms₁) ∧
        gamma interpretation S g' seed_c = gamma interpretation S g' mkSeed) ∨
      (TermShapeId msg₀.ratchetKey ∧
        AuthenticDecryptRep interpretation r₀ S g' ms₁ body ptext msg₀ st₀ mkSeed k_own)) :
    ∃ (rk_c seed_c : DY.Bytes) (c'_c : RecvChain) (t' : DY.Bytes) (msg' : TRSignalMsg)
      (pqSalt ptTerm spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      TermShapeId rk_c ∧
      gamma interpretation S g' rk_c = gamma interpretation S g' msg₀.ratchetKey ∧
      gamma interpretation S g' seed_c = gamma interpretation S g' mkSeed ∧
      consumeMessageKey (trDhRatchetState st₀ rk_c ((runTraceMoves r₀ ms₁).length + 2)).2
        msg'.counter = some (seed_c, c'_c) ∧
      t' ∈ recvRepresentations interpretation r₀ S g' ms₁ body ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t' = some msg' ∧
      msg'.version = messageVersion ∧
      msg'.ratchetKey = rk_c ∧
      msg'.counter = UInt32.ofBitVec m.counter ∧
      Spqr.spqrRecv (trDhRatchetState st₀ rk_c ((runTraceMoves r₀ ms₁).length + 2)).1.spqr
        msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      gamma interpretation S g' spqr' = newPqrState ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed_c).macKey
        (trDhRatchetState st₀ rk_c ((runTraceMoves r₀ ms₁).length + 2)).1.peerIk
        (trDhRatchetState st₀ rk_c ((runTraceMoves r₀ ms₁).length + 2)).1.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed_c).cipherKey (trMsgKeys pqSalt seed_c).iv
        msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g' t' = body ∧
      gamma interpretation S g' ptTerm = ptext ∧
      ∃ (st_s : TRState) (t_c coinsLen : Nat),
        st_s ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
        msg'.pqRatchet =
          ({ st := st_s.spqr, coins := randTerm t_c coinsLen } :
            DY.Spqr.SendMsg.SubF DY.Bytes).pack := by
  suffices ∃ (rk_c seed_c : DY.Bytes) (c'_c : RecvChain) (t' : DY.Bytes) (msg' : TRSignalMsg)
      (pqSalt ptTerm : DY.Bytes),
      TermShapeId rk_c ∧
      gamma interpretation S g' rk_c = gamma interpretation S g' msg₀.ratchetKey ∧
      gamma interpretation S g' seed_c = gamma interpretation S g' mkSeed ∧
      consumeMessageKey (trDhRatchetState st₀ rk_c ((runTraceMoves r₀ ms₁).length + 2)).2
        msg₀.counter = some (seed_c, c'_c) ∧
      t' ∈ recvRepresentations interpretation r₀ S g' ms₁ body ∧
      t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      gamma interpretation S g' t' = body ∧
      parseTrSignalMsg t' = some msg' ∧
      msg'.version = msg₀.version ∧
      msg'.ratchetKey = rk_c ∧
      msg'.counter = msg₀.counter ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed_c).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed_c).cipherKey (trMsgKeys pqSalt seed_c).iv
        msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g' ptTerm = ptext ∧
      ∃ (st_s : TRState) (t_c coinsLen : Nat),
        st_s ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
        msg'.pqRatchet =
          ({ st := st_s.spqr, coins := randTerm t_c coinsLen } :
            DY.Spqr.SendMsg.SubF DY.Bytes).pack by
    rcases this with ⟨rk_c, seed_c, c'_c, t', msg', pqSalt, ptTerm, hrk_c_sid, hγ_rk_c, hγ_seed_c,
      hcons_c, ht'_rep, ht'_kn, hpqSalt_kn, ht'_gam, hparse', hver', hrk', hctr', hne, hmac',
      hdec', hpt_gam, hpq_prov⟩
    let st1_c := (trDhRatchetState st₀ rk_c ((runTraceMoves r₀ ms₁).length + 2)).1
    rcases (spqrRecv_step_bridge_of_not_empty_pending interpretation hEq r₀ S hS g' ms₁ p stateIdx
      recBytes body rec st₀ st1_c g_rw t' msg' m newPqrState pqrKey
      hst hrecBytes hrel rfl hcanon_q ht'_rep hparse' htry hne hrecv_spqr).2.exists_step with
      ⟨spqrMsgIdx, spqr', key, hspqr_step, hspqr'_gam, _⟩
    exact ⟨rk_c, seed_c, c'_c, t', msg', pqSalt, ptTerm, spqr', key, spqrMsgIdx,
      hrk_c_sid, hγ_rk_c, hγ_seed_c, hctr'.symm ▸ hcons_c, ht'_rep, hpqSalt_kn, ht'_kn,
      hparse', hver'.trans hver₀, hrk', hctr'.trans hctr₀, hspqr_step, hspqr'_gam, hmac',
      hdec', ht'_gam, hpt_gam, hpq_prov⟩
  rcases hDisj with
    ⟨rk_c, hrk_c_sid, hrk_c_kn, hγ_rk_c, hseed_c_kn, hγ_seed_c⟩ | ⟨hrk₀_sid, hAuth⟩
  · let tr := runTraceMoves r₀ ms₁
    let seed_c := (kdfCk (chainKeyAt (createChain st₀.rk rk_c st₀.dhs).2 msg₀.counter.toNat)).2
    let pqSalt := litOf (gamma interpretation S g' k_own)
    have hpqSalt_kn : pqSalt.AttackerKnows tr := G1.knows_litOf _ _
    have hprk_kn := KdfExtract.attacker_knows_kdfExtract _ _ tr hpqSalt_kn hseed_c_kn
    have hinfo_kn : (lit "WhisperMessageKeys").AttackerKnows tr :=
      Literal.attacker_knows_literalToBytes _ _
    have hlit := fun b => Literal.attacker_knows_literalToBytes b tr
    have hck_kn : (trMsgKeys pqSalt seed_c).cipherKey.AttackerKnows tr :=
      KdfExtract.attacker_knows_kdfExtract _ _ tr hprk_kn
        (Concat.attacker_knows_concat _ _ tr hinfo_kn (hlit _))
    have hmk_kn : (trMsgKeys pqSalt seed_c).macKey.AttackerKnows tr :=
      KdfExtract.attacker_knows_kdfExtract _ _ tr hprk_kn
        (Concat.attacker_knows_concat _ _ tr hck_kn
          (Concat.attacker_knows_concat _ _ tr hinfo_kn (hlit _)))
    have hiv_kn : (trMsgKeys pqSalt seed_c).iv.AttackerKnows tr :=
      KdfExtract.attacker_knows_kdfExtract _ _ tr hprk_kn
        (Concat.attacker_knows_concat _ _ tr hmk_kn
          (Concat.attacker_knows_concat _ _ tr hinfo_kn (hlit _)))
    obtain ⟨t', msg', ptTerm, ht'_rep, ht'_kn, ht'_gam, hparse', hver', hrk', hctr',
      hnot_empty, hmac', hdec', hpt_gam, hpq_prov⟩ :=
      forged_rep_of_rkSwap_keysKnown_prov hEq hmp' hfit hpq htry ht₀ hparse₀ hrk_c_kn hγ_rk_c
        hγ_seed_c (gamma_litOf interpretation S g' _) hck_kn hmk_kn hiv_kn hMacBytes hPeerK hMyK
        hDecOk
    exact ⟨rk_c, seed_c, _, t', msg', pqSalt, ptTerm, hrk_c_sid, hγ_rk_c, hγ_seed_c,
      (consumeMessageKey_trDhRatchetState_rkSwap_of_msg₀ st₀ msg₀
        ((runTraceMoves r₀ ms₁).length + 2) mkSeed c'₀ rk_c hcons₀).1,
      ht'_rep, ht'_kn, hpqSalt_kn, ht'_gam, hparse', hver', hrk', hctr', hnot_empty, hmac', hdec',
      hpt_gam, hpq_prov⟩
  · obtain ⟨t', msg', ptTerm, pqSalt, ht'_rep, ht'_kn, hpqSalt_kn, hpqSalt_gam, ht'_gam,
      hparse', hver', hrk', hctr', _, hmac', hdec', hpt_gam⟩ := hAuth
    rcases honest_encrypt_mac_pqRatchet_prov_or_keysKnown_tr hmp'.2.1.2.2.1.1 ht'_kn hparse'
        hmac' with
      ⟨st_s, t_c, coinsLen, hst_s, hpq_eq, hnot_empty⟩ | ⟨hck_kn, hmk_kn, hiv_kn⟩
    · exact ⟨msg₀.ratchetKey, mkSeed, c'₀, t', msg', pqSalt, ptTerm, hrk₀_sid, rfl, rfl, hcons₀,
        ht'_rep, ht'_kn, hpqSalt_kn, ht'_gam, hparse', hver', hrk', hctr', hnot_empty, hmac', hdec',
        hpt_gam, ⟨st_s, t_c, coinsLen, hst_s, hpq_eq⟩⟩
    · obtain ⟨t'', msg'', ptTerm'', ht''_rep, ht''_kn, ht''_gam, hparse'', hver'', hrk'', hctr'',
        hnot_empty'', hmac'', hdec'', hpt_gam'', hpq_prov''⟩ :=
        forged_rep_of_rkSwap_keysKnown_prov hEq hmp' hfit hpq htry ht₀ hparse₀
          (ratchetKey_attackerKnows_of_parseTrSignalMsg_step ht₀.1 hparse₀) rfl rfl hpqSalt_gam
          hck_kn hmk_kn hiv_kn hMacBytes hPeerK hMyK hDecOk
      exact ⟨msg₀.ratchetKey, mkSeed, c'₀, t'', msg'', pqSalt, ptTerm'', hrk₀_sid, rfl, rfl, hcons₀,
        ht''_rep, ht''_kn, hpqSalt_kn, ht''_gam, hparse'', hver'', hrk'', hctr'', hnot_empty'',
        hmac'', hdec'', hpt_gam'', hpq_prov''⟩

section RatchetDHCore
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open Symbolic.Swarm.TRREF.SpqrSemOf (saltToBytes)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG.R3 (ratchetStateOf dhRatchetStep_ok_inv)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction aesCbcDecryptSymbol)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)

variable {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {g : Ghost} {ms₁ : List Move} {body : HwBytes} {st₀ : TRState} {t k_own seed : DY.Bytes}
  {msg₀ : TRSignalMsg} {m : SignalMessage} {mkGen : MessageKeyGenerator} {pqrKey : HKDF.Salt}

theorem mkGen_eq_of_chainKey {ck_adv : ChainKey} {cnt : BitVec 32}
    (hMkGen : mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F)
    (hSeedEq : (ck_adv.messageKeys (sha256CompressFunction interpretation)).seed =
      gamma interpretation S g seed)
    (hCntEq : (ck_adv.messageKeys (sha256CompressFunction interpretation)).counter = cnt) :
    mkGen = ⟨gamma interpretation S g seed, cnt⟩ := by
  rw [hMkGen]; change ck_adv.messageKeys (sha256CompressFunction interpretation) = _
  rcases h : ck_adv.messageKeys (sha256CompressFunction interpretation) with ⟨sd, ct⟩
  rw [h] at hSeedEq hCntEq; dsimp only at hSeedEq hCntEq; subst hSeedEq hCntEq; rfl

theorem recvRep_update {g' : Ghost}
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse : parseTrSignalMsg t = some msg₀)
    (ht_g : gamma interpretation S g' t = gamma interpretation S g t)
    (hw_g : gamma interpretation S g' msg₀.wire = gamma interpretation S g msg₀.wire)
    (hm_g : gamma interpretation S g' msg₀.mac = gamma interpretation S g msg₀.mac)
    (hct_g : gamma interpretation S g' msg₀.ciphertext = gamma interpretation S g msg₀.ciphertext)
    (hrk_g : gamma interpretation S g' msg₀.ratchetKey = gamma interpretation S g msg₀.ratchetKey)
    (hpq_g : gamma interpretation S g' msg₀.pqRatchet = gamma interpretation S g msg₀.pqRatchet) :
    t ∈ recvRepresentations interpretation r₀ S g' ms₁ body := by
  refine ⟨ht.1, ht_g.trans ht.2.1, ht.2.2.1, fun m' hm' => ?_⟩
  rcases Option.some.inj (hparse.symm.trans hm') with rfl
  have h₀ := ht.2.2.2 msg₀ hparse
  refine ⟨hw_g.trans h₀.1, hm_g.trans h₀.2.1, h₀.2.2.1, fun parsed hparsed => ?_⟩
  have hp := h₀.2.2.2 parsed hparsed
  exact ⟨hct_g.trans hp.1, hrk_g.trans hp.2.1, hpq_g.trans hp.2.2.1, hp.2.2.2⟩

theorem macBytes_of_stateRel {st_prov : TRState} {sess : Session HwBytes} {remIk : IdentityKey}
    {addr : Option HwBytes}
    (hrel₀_sess : StateRel interpretation S g st₀ (sessionToRecordRec sess))
    (hks₀ : TRKeyShape interpretation S g st₀)
    (hIkEq : st_prov.peerIk = st₀.peerIk ∧ st_prov.myIk = st₀.myIk)
    (hRem : sess.state.remoteIdentity = some remIk)
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₀ : parseTrSignalMsg t = some msg₀)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hk_own_gam : gamma interpretation S g k_own = spqrKeyBytes (saltToBytes pqrKey))
    (hmkGen_eq : mkGen = ⟨gamma interpretation S g seed, m.counter⟩)
    (hMac : m.verifyMacWithAddresses (cryptoOf' interpretation).F addr remIk
      sess.state.localIdentity
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true) :
    body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire) := by
  have hmk_mk := (SendRetCoins.gamma_trMsgKeys_eq_generateKeys interpretation S g
    k_own seed m.counter pqrKey hk_own_gam).2.1
  obtain ⟨_, _, _, hloc_ser, ⟨rem0, hrem0, hrem_ser⟩, _⟩ :=
    SendRetCoins.stateRel_sessionToRecordRec_extract_TR interpretation S g st₀ sess hrel₀_sess
  rw [hRem] at hrem0; cases Option.some.inj hrem0
  have hmac_ver : m.verifyMac (cryptoOf' interpretation).F remIk sess.state.localIdentity
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true := by
    simp only [SignalMessage.verifyMacWithAddresses, Bool.and_eq_true] at hMac; exact hMac.1
  unfold SignalMessage.verifyMac macLength at hmac_ver; dsimp only at hmac_ver
  have hmac_eq := (beq_iff_eq.mp hmac_ver).symm
  rw [_root_.Symbolic.Proofs.Swarm.SharedHelpers.tryFrom_serialized_eq htry] at hmac_eq
  rw [hmac_eq]
  exact SendRetCoins.gamma_computeMac_tr interpretation S g (trMsgKeys k_own seed).macKey
    st_prov.peerIk st_prov.myIk msg₀.wire remIk sess.state.localIdentity
    (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey (hmkGen_eq ▸ hmk_mk)
    (hIkEq.1 ▸ hrem_ser.trans hks₀.peerIk_ser) (hIkEq.2 ▸ hloc_ser.trans hks₀.myIk_ser)
    (body.take (body.length - 8)) (ht.2.2.2 msg₀ hparse₀).1.symm

theorem decOk_of_interpW {ptBytes : HwBytes}
    (hk_own_gam : gamma interpretation S g k_own = spqrKeyBytes (saltToBytes pqrKey))
    (hmkGen_eq : mkGen = ⟨gamma interpretation S g seed, m.counter⟩)
    (hDec : (Proofs.libsignal.SR.interpW interpretation).dec
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some ptBytes) :
    interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some ptBytes := by
  obtain ⟨hck_mk, _, hiv_mk, _⟩ := SendRetCoins.gamma_trMsgKeys_eq_generateKeys
    interpretation S g k_own seed m.counter pqrKey hk_own_gam
  rw [← hck_mk, ← hiv_mk]
  change (Proofs.libsignal.SR.interpW interpretation).dec
    (MessageKeyGenerator.generateKeys (cryptoOf' interpretation).F
      ⟨gamma interpretation S g seed, m.counter⟩ pqrKey).cipherKey
    (MessageKeyGenerator.generateKeys (cryptoOf' interpretation).F
      ⟨gamma interpretation S g seed, m.counter⟩ pqrKey).iv m.ciphertext = some ptBytes
  rwa [← hmkGen_eq]

theorem pureRatchetDH_step_core (hEq : ExternCryptoLawsHold interpretation)
    (hwf : ProtocolSetupWF r₀) (hS : S = compSemOf interpretation r₀)
    {who : List Participant} {τ : List MachineEvent} {p : Participant} {stateIdx₀ : Nat}
    {g_rw : RecvWireGhost} {rngBytes newPqrState : HwBytes} {remIk : IdentityKey}
    {addr : Option HwBytes} {ck ck_adv ck_next : ChainKey} {r1 r_adv r2 : RatchetState}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ τ)
    (hst₀ : ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀)
    (hrel₀_sess : StateRel interpretation S g st₀ (sessionToRecordRec g_rw.sess))
    (hks₀ : TRKeyShape interpretation S g st₀)
    (ht : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₀ : parseTrSignalMsg t = some msg₀)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter) (hrng_len : rngBytes.length = 32)
    (hRem : g_rw.sess.state.remoteIdentity = some remIk)
    (hFind : (ratchetStateOf g_rw.sess.state).findReceiverChainKey m.senderRatchetKey = .ok none)
    (hDh : Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation) m.senderRatchetKey
      (Symbolic.Swarm.CREF.CliPure.RpkCli.pinCoins (some rngBytes)))
      (ratchetStateOf g_rw.sess.state) = (.ok ck, r1))
    (hNotLt : ¬ (m.counter < ck.index))
    (hJump : (m.counter - ck.index).toNat ≤ r1.maxForwardJumps)
    (hAdv : Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F m.senderRatchetKey
      m.counter (m.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next)
      r_adv = (.ok (), r2))
    (hMkGen : mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F)
    (hMac : m.verifyMacWithAddresses (cryptoOf' interpretation).F addr remIk
      g_rw.sess.state.localIdentity
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    let ts := (runTraceMoves r₀ ms₁).length + 2
    let g' : Ghost := { g with σ := FreshSigma.updateFreshAt g.σ ts 32 rngBytes }
    let k_own : DY.Bytes :=
      ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
    ∃ (seed : DY.Bytes) (c' : RecvChain),
      g'.σ ts 32 = rngBytes ∧ MatchedPrefix interpretation r₀ S who g' ms₁ τ ∧
      FreshSigma.TRSignalMsgStampsLt interpretation S g ts msg₀ ∧
      (∀ rk_c, gamma interpretation S g' rk_c = gamma interpretation S g' msg₀.ratchetKey →
        findRecvChain st₀.recv rk_c = none ∧ x25519LowOrder rk_c = false) ∧
      consumeMessageKey (TR.RecvDec.trDhRatchetState st₀ msg₀.ratchetKey ts).2 msg₀.counter =
        some (seed, c') ∧
      body.drop (body.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own seed).macKey st₀.peerIk st₀.myIk msg₀.wire) ∧
      (∀ pt, (Proofs.libsignal.SR.interpW interpretation).dec
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some pt →
        interpretation aesCbcDecryptSymbol
          [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
           (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some pt) := by
  intro ts g' k_own
  have htr_lt := FreshSigma.traceEntriesLt_of_reachable interpretation S g ts
    hmp.2.1.2.2.1.1 (by omega)
  have hst_lt := FreshSigma.traceEntriesLt_at?_st htr_lt
    (FreshSigma.at?_eq_some_of_getLocalState_some hst₀)
  have ht_lt := FreshSigma.traceEntriesLt_knows htr_lt ht.1
  have hmsg_lt := FreshSigma.stampsLt_parseTrSignalMsg ht_lt hparse₀
  have hgam := FreshSigma.gamma_updateFreshAt_of_stampsLt interpretation S g ts 32 rngBytes
  have hRng := FreshSigma.updateFreshAt_self g.σ ts 32 rngBytes
  have hmp' := FreshSigma.matchedPrefix_updateFreshAt hmp (ts := ts) (by omega) 32 rngBytes
  have hrel₀' := (FreshSigma.stateRel_updateFreshAt_of_stampsLt interpretation S g ts 32 rngBytes
    st₀ (sessionToRecordRec g_rw.sess) hst_lt).mpr hrel₀_sess
  have hks₀' := FreshSigma.trKeyShape_updateFreshAt_of_stampsLt (n := 32) (m := rngBytes) hst_lt hks₀
  have hst₀_rci := TR.RecvDecStep.trStateRkCkIk_of_getLocalState hmp'.2.1 hst₀
  have hCkLens := hst₀_rci.recv_ck_len interpretation S g' hwf hmp'.1
  have hTheir' : m.senderRatchetKey.bytes.toList = gamma interpretation S g' msg₀.ratchetKey :=
    ((ht.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1.symm.trans (hgam msg₀.ratchetKey hmsg_lt.2.2.1).symm
  have hPkLen : (gamma interpretation S g' msg₀.ratchetKey).length = 32 :=
    hTheir' ▸ m.senderRatchetKey.bytes.2
  have hTheir : m.senderRatchetKey = ⟨vec32 (gamma interpretation S g' msg₀.ratchetKey)⟩ := by
    cases hmk : m.senderRatchetKey; rw [hmk] at hTheir'
    exact congrArg PublicKey.mk (Subtype.ext
      (hTheir'.trans (TR.RecvDecStep.vec32_toList_of_length_eq_tr hPkLen).symm))
  have ht₀' := recvRep_update ht hparse₀ (hgam t ht_lt) (hgam msg₀.wire hmsg_lt.1)
    (hgam msg₀.mac hmsg_lt.2.1) (hgam msg₀.ciphertext hmsg_lt.2.2.2.1)
    (hgam msg₀.ratchetKey hmsg_lt.2.2.1) (hgam msg₀.pqRatchet hmsg_lt.2.2.2.2)
  have hJump' : (m.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps := by
    obtain ⟨_, _, _, _, _, _, _, hr1⟩ := dhRatchetStep_ok_inv hDh; rwa [hr1] at hJump
  obtain ⟨_, _, seed, c', hcons₀_bv, hSeedEq, hCntEq, _⟩ :=
    TR.RecvDecStep.stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interpretation S g' hEq
      (hrel := hrel₀') (hRkLen := hst₀_rci.rk_len interpretation S g' hwf hmp'.1)
      (hDhsLen := hks₀'.dhs_len) (hCkLens := hCkLens) (hTheir := hTheir) (hPkLen := hPkLen)
      (hRng := hRng) (hRngLen := hrng_len)
      (hspqr' := SendRetCoins.gamma_litOf interpretation S g' newPqrState)
      (hFindNone := hFind) (hStep := hDh) (hNotLt := hNotLt) (hJump := hJump')
      (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
  have hcons₀ : consumeMessageKey (TR.RecvDec.trDhRatchetState st₀ msg₀.ratchetKey ts).2
      msg₀.counter = some (seed, c') := hctr₀ ▸ hcons₀_bv
  have hk_own_gam := (TR.RecvDecStep.spqrRecv_step_gamma_state_and_key interpretation hEq r₀ S hS
    g' ms₁ body st₀ g_rw t msg₀ m newPqrState pqrKey (congrArg SessionRec.pqRatchetState hrel₀'.2)
    ht₀' hparse₀ htry hrecv_spqr).2
  have hmkGen_eq := mkGen_eq_of_chainKey hMkGen hSeedEq hCntEq
  have hMacBytes := macBytes_of_stateRel hrel₀' hks₀' ⟨rfl, rfl⟩ hRem ht₀' hparse₀ htry
    hk_own_gam hmkGen_eq hMac
  have hkeys_lt := FreshSigma.stampsLt_trMsgKeys
    ((FreshSigma.stampsLt_spqrRecvKey_pack interpretation S g ts ⟨st₀.spqr, msg₀.pqRatchet⟩).mpr
      ⟨hst_lt.2.2.2.2.2.1, hmsg_lt.2.2.2.2⟩)
    (FreshSigma.stampsLt_consumeMessageKey
      ⟨hmsg_lt.2.2.1, (FreshSigma.stampsLt_createChain hst_lt.2.2.1 hmsg_lt.2.2.1
        hst_lt.2.2.2.1).2⟩ hcons₀).1
  refine ⟨seed, c', hRng, hmp', hmsg_lt, fun rk_c hγ_rk_c =>
      ⟨(G1.findRecvChain_eq_none_of_dhRatchetStep_rkSwap (msg₀ := msg₀) interpretation S g'
          hrel₀' hCkLens hFind hTheir hγ_rk_c).1,
       G1.x25519LowOrder_false_of_dhRatchetStep_rkSwap (msg₀ := msg₀) interpretation S g' hEq
         (hTheir₀ := hTheir) (hPkLen₀ := hPkLen) (hγ_rk_c := hγ_rk_c) (hDh := hDh)⟩,
    hcons₀,
    by rw [← hgam _ (FreshSigma.stampsLt_computeMac hkeys_lt.2.1 hst_lt.2.1 hst_lt.1 hmsg_lt.1)]
       exact hMacBytes,
    fun pt hDec => by
      rw [← hgam _ hkeys_lt.1, ← hgam _ hkeys_lt.2.2]
      exact decOk_of_interpW hk_own_gam hmkGen_eq hDec⟩

end RatchetDHCore

end Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval
