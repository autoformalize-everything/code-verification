/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieNormPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBinPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.SR.SendSpecWPure

/-!
# Record Relation Core for Pre-Key Session Start

Proves `RpkRecRel` between Bob's post-handshake symbolic state `rpkR_finalSt w` and the serialized
session record `sm.state` from `AcceptTieD` and the bundled model glue `RpkT1Glue`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

open CryptoGames.LibsignalSession (maxForwardJumps)
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.TripleRatchet (chainKeyAt)
open DY.Libsignal.TripleRatchet.Refinement (vec32)

cref_open
open CryptoGames CryptoGames.LibsignalSession
open CryptoProofLib.Refinement (ExternInterpretation)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)

/-- The TR DH ratchet step from Bob's initial state on the peer's ratchet key `rt` is Bob's
ratcheted state and chain. -/
theorem rpkT1_trDh_bobInitSt (a : Participant) (ikB ikA : DY.Bytes)
    (keys : PQXDH.HandshakeKeys) (sS rt : DY.Bytes) (n : Nat) :
    TR.RecvDec.trDhRatchetState (bobInitSt a ikB ikA keys sS rt) rt n =
      (bobRatchetedSt a ikB ikA keys sS rt (randTerm n 32), bobRatchetedChain keys rt sS) := rfl

theorem rpkT1_recordBytes_of_binSessionInv
    {st' : SessionState HwBytes} {aliceBaseBytes : HwBytes} {f248 regIdB : BitVec 32}
    {smState : HwBytes} (hbin : TR.Pure.BinSessionInv (bobNewSession st' aliceBaseBytes f248 regIdB))
    (hsm : smState = CryptoVerification.E2E.Record.encodeRecord
      ⟨some (bobNewSession st' aliceBaseBytes f248 regIdB)⟩) :
    smState = recordBytes (sessionToRecordRec (bobNewSession st' aliceBaseBytes f248 regIdB)) :=
  recordBytes_bobNewSession_of_binSessionInv hbin hsm

/-- Bundled model-to-binary glue hypotheses for `rpkT1_of_glue` on a successful `BobStartOk` witness. -/
structure RpkT1Glue (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (p : PreKeyFields) (d : HwBytes)
    (ms : List Move) (a : Participant) (kh : PQXDH.BobKeyHandles) (regA : Nat)
    (mh : PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (w : BobStartOk (runTraceMoves r ms) r.bob a kh regA mh pqIdx spqrMsgIdx) : Prop where
  reach : (runTraceMoves r ms).Reachable reachability
  rel0 : ∀ s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)),
    AcceptSt0ModelInvs interpretation r p s.state →
    TR.StateRel interpretation S g (bobInitSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey)
      (sessionToRecordRec (RpkDHa.rpkSessionNorm (rpkSpkPub interpretation r) s))
  rkLen : (gamma interpretation S g w.keys.rk).length = 32
  dhsLen : (gamma interpretation S g w.spk).length = 32
  their : p.inner.senderRatchetKey = ⟨vec32 (gamma interpretation S g w.msg.ratchetKey)⟩
  pkLen : (gamma interpretation S g w.msg.ratchetKey).length = 32
  rng : g.σ (runTraceMoves r ms).length 32 = d
  dLen : d.length = 32
  ctr : UInt32.ofBitVec p.inner.counter = w.msg.counter
  spqr : ∀ (st0 : SessionState HwBytes) (newPqr : HwBytes) (key : CryptoGames.HKDF.Salt),
    AcceptSt0ModelInvs interpretation r p st0 →
    (pureSpqrEmptyAsNone (sha256CompressFunction interpretation)
        (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
        (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation)).recv
      st0.pqRatchetState p.inner.pqRatchet = Except.ok (newPqr, key) →
    gamma interpretation S g w.spqr' = newPqr
  fresh : ∀ j < w.msg.counter.toNat, DY.Libsignal.TripleRatchet.receiverKeyUsedB (runTraceMoves r ms)
      ((rpkR_finalSt w).sessionInfo r.bob)
      (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
        (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
      (UInt32.ofNat j) 2 = false

/-- Proves `RpkRecRel` between `rpkR_finalSt w` and `sm.state` from `AcceptTieD` and `RpkT1Glue`. -/
theorem rpkT1_of_glue {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    {p : PreKeyFields} {d pt : HwBytes} {sm : StateAndMessage}
    (hD : AcceptD.AcceptTieD interpretation r p d pt sm)
    (_hsmLen : sm.state.length < 2 ^ 64) {ms : List Move} {a : Participant}
    {kh : PQXDH.BobKeyHandles} {regA : Nat} {mh : PQXDH.PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} (shown : Nat)
    {w : BobStartOk (runTraceMoves r ms) r.bob a kh regA mh pqIdx spqrMsgIdx}
    (G : RpkT1Glue interpretation r S g p d ms a kh regA mh pqIdx spqrMsgIdx w) :
    RpkRecRel interpretation S g
      (runTraceMoves r (ms ++ [.bobStart r.bob a kh regA mh pqIdx spqrMsgIdx shown]))
      r.bob (rpkR_finalSt w) sm.state := by
  obtain ⟨st0, st', _, ⟨_, f248, _, hbin, hsm⟩, hinv, _, hdec⟩ := hD
  have hrc0 : st0.receiverChains = [] := by obtain ⟨_, _, h, -⟩ := hinv; exact h
  obtain ⟨_, _, _, hTr, hSt2⟩ := Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hdec
  obtain ⟨_, _, r2, _, newPqrState, pqrKey, hEnsure, hConsume, hspqr, hMac, _, hTrOut⟩ :=
    Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv hTr
  have hst' : st' = { st0 with
      rootKey := r2.rootKey, previousCounter := r2.previousCounter,
      senderChain := r2.senderChain, receiverChains := r2.receiverChains,
      pqRatchetState := newPqrState, pendingPreKey := false } := by rw [hSt2, hTrOut]
  have hNoFind : ∀ ck', (Proofs.libsignal.RngG.R3.ratchetStateOf st0).findReceiverChainKey
      p.inner.senderRatchetKey = .ok (some ck') → False := fun ck' hFind => by
    obtain ⟨_, rc', _, hrc', _, _⟩ :=
      Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
    have hmem : rc' ∈ st0.receiverChains := List.mem_of_getElem? hrc'
    rw [hrc0] at hmem
    cases hmem
  cases Proofs.libsignal.RngG.R3.decryptOkBranch_of_ensure_consume hEnsure hConsume hMac with
  | skipped ck' hFind _ _ _ => exact (hNoFind ck' hFind).elim
  | existing ck' _ _ _ hFind _ _ _ _ _ _ _ => exact (hNoFind ck' hFind).elim
  | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
    have hJump' : (p.inner.counter - ck.index).toNat ≤ maxForwardJumps := by rwa [hr1_eq] at hJump
    let s0 : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)) :=
      { state := st0, pendingPreKey := none, pendingKyberPreKey := none,
        aliceBaseKey := p.baseKey.take 33, remoteRegistrationId := f248,
        localRegistrationId := r.regIdB }
    have h := RpkDHa.rpkD_stateRel_and_consumeMessageKey_of_dhRatchetStep interpretation S g hEq
      (s := s0) (P := rpkSpkPub interpretation r) (hrel := G.rel0 s0 hinv) (hRkLen := G.rkLen)
      (hDhsLen := G.dhsLen) (hCkLens := by intro c hc; simp [bobInitSt] at hc) (hTheir := G.their)
      (hPkLen := G.pkLen) (hRng := G.rng) (hRngLen := G.dLen)
      (hspqr' := G.spqr st0 newPqrState pqrKey hinv hspqr) (hFindNone := hFind) (hStep := hDh)
      (hNotLt := hNotLt) (hJump := hJump') (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
    rw [rpkT1_trDh_bobInitSt] at h; dsimp only at h
    obtain ⟨-, mks', seed, c', hcons, -, -, -, -, -, -, -, hRel, hRcMem, hMks'⟩ := h
    rw [G.ctr] at hcons
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hcons.symm.trans w.hcons))
    let s1 := bobNewSession st' (p.baseKey.take 33) f248 r.regIdB
    have hs1_eq : s1 = { s0 with
        state := { s0.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter,
          senderChain := r2.senderChain, receiverChains := r2.receiverChains,
          pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none } := by
      dsimp only [s1, bobNewSession, s0]; rw [hst']
    have hRc1 : ∀ rc ∈ s1.state.receiverChains, rc = ⟨p.inner.senderRatchetKey, some ck_next, mks'⟩ := by
      intro rc hrc; rw [hs1_eq] at hrc
      exact (hRcMem rc hrc).elim (fun h => by have : rc ∈ st0.receiverChains := h; rw [hrc0] at this; cases this) id
    have hidx : (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).index = 0 := rfl
    refine ⟨sessionToRecordRec s1, recordBytes_bobNewSession_of_binSessionInv hbin hsm,
      by rw [hs1_eq]; exact hRel, ?_, ?_⟩
    · intro c hc k hk
      obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hc
      obtain rfl := hRc1 rc hrc
      obtain ⟨mk, hmk, rfl⟩ := List.mem_map.1 hk
      obtain ⟨j, hj, -, hctr, -, hseed, -⟩ := hMks' mk hmk
      have hctr' : UInt32.ofBitVec mk.counter = UInt32.ofNat j := by rw [hctr, hidx]; simp
      have hj' : j < w.msg.counter.toNat := by rw [G.ctr, hidx] at hj; simpa using hj
      obtain ⟨skIdx, srcIdx, hlog, hsk, hrk⟩ := rpkRR_skipped_T3_run shown w G.reach hj' (G.fresh j hj')
      refine ⟨w.msg.ratchetKey, 2, srcIdx, skIdx, (DY.Libsignal.TripleRatchet.kdfCk (chainKeyAt
          (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2,
        by simpa only [hctr'] using hlog, by simp [hsk], by simp [hctr', hrk], hseed.symm, ?_, ?_⟩
      · show p.inner.senderRatchetKey.serialize = _
        rw [G.their]
        exact congrArg (0x05#8 :: ·)
          (Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ G.pkLen)
      · dsimp only [rpkR_finalSt, bobRatchetedSt, bobRatchetedChain,
          DY.Libsignal.TripleRatchet.setRecvChain, DY.Libsignal.TripleRatchet.findRecvChain, List.map]
        by_cases h : (w.msg.ratchetKey == w.c'.ratchetKey) = true
        · simp [(beq_iff_eq.mp h).symm]
        · simp [h]
    · exact TR.RecvDecStep.nodup_and_lt_of_dhRatchetStep_tr (s := s0) (s' := s1) hFind hDh hNotLt
        hAdv hNext hSet (congrArg (fun x => x.state.receiverChains) hs1_eq)
        ⟨by simp [s0, hrc0, sessionToRecordRec, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec],
         by simp [s0, hrc0, sessionToRecordRec, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec],
         by simp [s0, hrc0, sessionToRecordRec, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec]⟩

/-- Relates `p.inner.senderRatchetKey` and `p.inner.counter` to the `gamma` image and counter of a
parsed `TRSignalMsg` satisfying `FaithfulInner`. -/
theorem rpkT1_msgTie_of_faithfulInner {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t : DY.Bytes}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg} {p : PreKeyFields}
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg)
    (hF : FaithfulInner interpretation S g t p) :
    gamma interpretation S g msg.ratchetKey = p.inner.senderRatchetKey.bytes.toList ∧
      p.inner.senderRatchetKey = ⟨vec32 (gamma interpretation S g msg.ratchetKey)⟩ ∧
      (gamma interpretation S g msg.ratchetKey).length = 32 ∧
      UInt32.ofBitVec p.inner.counter = msg.counter := by
  obtain ⟨msg', hp', _, _, _, _, hrk, _, hctr, _⟩ := hF
  rw [hparse] at hp'; cases hp'
  have hlen : (gamma interpretation S g msg.ratchetKey).length = 32 :=
    hrk ▸ p.inner.senderRatchetKey.bytes.2
  refine ⟨hrk, ?_, hlen, UInt32.toNat_inj.mp (by rw [UInt32.toNat_ofBitVec]; exact hctr.symm)⟩
  cases hmk : p.inner.senderRatchetKey with
  | mk b =>
    rw [hmk] at hrk
    exact congrArg _ (Subtype.ext (hrk.symm.trans
      (Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hlen).symm))

end Symbolic.Swarm.CREF.CliPure
