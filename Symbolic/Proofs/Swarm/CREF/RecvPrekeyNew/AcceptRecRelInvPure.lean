/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieAuxPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Refinement.LemmasPure

/-!
# Ratchet-Branch Inversion for Pre-Key Session Decryption

Inverts an accepting `tryDecryptWithStateW` execution on a fresh pre-key session state with no
existing receiver chains into the DH ratchet step, chain advance, MAC verification, and AES-CBC
decryption witnesses.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.AcceptD

cref_open
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoProofLib.Refinement
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (StateAndMessage)
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.PQXDH
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.CREF.CliPure (AcceptRecTie AcceptSt0ModelInvs pureSpqrEmptyAsNone)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pureCoinsOf)

theorem rpkI_acceptTieD_ratchet_inv {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {p : PreKeyFields} {d pt : HwBytes} {sm : StateAndMessage}
    (h : ∃ (st0 st' : SessionState HwBytes) (expected : Option HwBytes),
      AcceptRecTie r p (p.baseKey.take 33) st' sm ∧
      AcceptSt0ModelInvs interpretation r p st0 ∧
      (∀ sc, st0.senderChain = some sc → sc.ratchetKey.privateKey.bytes = List.Vector.ofFn (fun i =>
          (DY.Libsignal.TripleRatchet.Refinement.clamp (secretBytes r 2)).getD i.val 0#8)) ∧
      Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
          (Proofs.libsignal.Hooks2.cryptoOf' interpretation) (interpW interpretation)
          (pureSpqrEmptyAsNone (sha256CompressFunction interpretation)
            (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
            (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation))
          expected p.inner .preKey (pureCoinsOf d)) st0 = (.ok pt, st')) :
    let C := Proofs.libsignal.Hooks2.cryptoOf' interpretation
    let F := sha256CompressFunction interpretation
    let their := p.inner.senderRatchetKey
    ∃ (st0 st' : SessionState HwBytes) (expected : Option HwBytes) (remIk : IdentityKey)
      (ck ck_adv ck_next : ChainKey) (r1 r_adv r2 : RatchetState) (newPqrState : HwBytes)
      (pqrKey : CryptoGames.HKDF.Salt) (f248 : BitVec 32),
      AcceptSt0ModelInvs interpretation r p st0 ∧
      (∀ sc, st0.senderChain = some sc → sc.ratchetKey.privateKey.bytes = List.Vector.ofFn (fun i =>
          (DY.Libsignal.TripleRatchet.Refinement.clamp (secretBytes r 2)).getD i.val 0#8)) ∧
      st0.remoteIdentity = some remIk ∧
      (pureSpqrEmptyAsNone (sha256CompressFunction interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation)).recv
        st0.pqRatchetState p.inner.pqRatchet = .ok (newPqrState, pqrKey) ∧
      (Proofs.libsignal.RngG.R3.ratchetStateOf st0).findReceiverChainKey their = .ok none ∧
      Mut.exec (RatchetState.dhRatchetStep C their (pureCoinsOf d))
        (Proofs.libsignal.RngG.R3.ratchetStateOf st0) = (.ok ck, r1) ∧
      ck.index = 0 ∧ ¬ (p.inner.counter < ck.index) ∧
      (p.inner.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps ∧
      Mut.exec (RatchetState.advanceChain F their p.inner.counter
        (p.inner.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) ∧
      ck_adv.nextChainKey F = .ok ck_next ∧
      Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2) ∧
      p.inner.verifyMacWithAddresses F expected remIk st0.localIdentity
        ((ck_adv.messageKeys F).generateKeys F pqrKey).macKey = true ∧
      (Proofs.libsignal.SR.interpW interpretation).dec ((ck_adv.messageKeys F).generateKeys F pqrKey).cipherKey
        ((ck_adv.messageKeys F).generateKeys F pqrKey).iv p.inner.ciphertext = some pt ∧
      st' = { st0 with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter,
        senderChain := r2.senderChain, receiverChains := r2.receiverChains,
        pqRatchetState := newPqrState, pendingPreKey := false } ∧
      sm.state = CryptoVerification.E2E.Record.encodeRecord
        ⟨some { state := st', pendingPreKey := none, pendingKyberPreKey := none,
                aliceBaseKey := p.baseKey.take 33, remoteRegistrationId := f248,
                localRegistrationId := r.regIdB }⟩ := by
  obtain ⟨st0, st', expected, ⟨_, f248, _, _, hstate⟩, hinv, hsk, hdec⟩ := h
  have ⟨_, _, hrc_empty, _⟩ := hinv
  obtain ⟨remIk, _, hRem, hTr, hSt2⟩ := Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hdec
  obtain ⟨_, _, r2, _, newPqrState, pqrKey, hEnsure, hConsume, hSpqr, hMac, hDec, hTrOut⟩ :=
    Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv hTr
  have hNoFind : ∀ ck', (Proofs.libsignal.RngG.R3.ratchetStateOf st0).findReceiverChainKey
      p.inner.senderRatchetKey = .ok (some ck') → False := fun ck' hFind => by
    obtain ⟨_, rc', _, hrc', _, _⟩ := Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
    have hmem : rc' ∈ st0.receiverChains := List.mem_of_getElem? hrc'
    rw [hrc_empty] at hmem
    cases hmem
  cases Proofs.libsignal.RngG.R3.decryptOkBranch_of_ensure_consume hEnsure hConsume hMac with
  | skipped ck' hFind _ _ _ => exact (hNoFind ck' hFind).elim
  | existing ck' _ _ _ hFind _ _ _ _ _ _ _ => exact (hNoFind ck' hFind).elim
  | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet hMkGen hMac' =>
    obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
    subst hMkGen
    exact ⟨st0, st', expected, remIk, ck, ck_adv, ck_next, r1, r_adv, r2,
      newPqrState, pqrKey, f248, hinv, hsk, hRem, hSpqr, hFind, hDh,
      Proofs.libsignal.RngG.R3.dhRatchetStep_ok_index_eq_zero hDh, hNotLt,
      by have : r1.maxForwardJumps = CryptoGames.LibsignalSession.maxForwardJumps := by rw [hr1_eq]
         omega,
      hAdv, hNext, hSet, hMac', hDec, by rw [hSt2, hTrOut], hstate⟩

end Symbolic.Swarm.CREF.CliPure.AcceptD

namespace Symbolic.Swarm.CREF.CliPure
export AcceptD (rpkI_acceptTieD_ratchet_inv)
end Symbolic.Swarm.CREF.CliPure
