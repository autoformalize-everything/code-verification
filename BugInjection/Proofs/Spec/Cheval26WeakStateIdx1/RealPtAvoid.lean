/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtPrefixInv78a
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad

/-!
# Real-Primitive `PtAvoidFull` & Reachable-Step Preservation for `Cheval26WeakStateIdx1`

Generalizes the `compI0`-pinned `PtAvoidFull` node lemmas and reachable-step preservation lemmas of
`PtDead38`, `PtDead78`, `PtPrefixReach`, `PtPrefixSteps`, and `PtPrefixInv78a` to any
`(i, W)` satisfying `ExternCryptoLawsHold i` and `HooksMatchInterpretation i W`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtAvoid

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli (HooksMatchInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Refinement
  (ExternCryptoLawsHold aesCbcEncryptSymbol x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (hooks_encaps_drop_length memoInjGt_createChain_of_laws memoInjGt_dhPk_of_laws
   memoInjGt_dh_of_laws memoInjGt_iniAliceStartState_of_aliceVis_hooks
   memoInjGt_kemEncap_snd_of_hooks)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown hiding bytes_rec_gAll
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead35
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead38
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead78
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixReach
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixSteps
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78a
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace

theorem hooks_encaps_take_length (W : CliHooks)
    (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32) :
    (((W.Q.encaps pk rand).1.toList ++ (W.Q.encaps pk rand).2.toList).take 1568).length = 1568 := by
  have h1 : (W.Q.encaps pk rand).1.toList.length = 1568 := (W.Q.encaps pk rand).1.2
  have htake : ∀ {l1 l2 : List (BitVec 8)}, l1.length = 1568 → (l1 ++ l2).take 1568 = l1 := by
    intro l1 l2 hl; rw [← hl]; exact List.take_left
  rw [htake h1, h1]

theorem setupPublic_6_gamma_length {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    (hcompat : Compat i r S g) (hwf : RecordsWF r) :
    (gamma i S g (setupPublic r 6)).length = 1568 := by
  have h6 : setupPublic r 6 = r.pqpkPubTerm := rfl
  rw [h6, hcompat.2.1 r.pqpkPubTerm (by simp)]
  exact hwf.2.2.2.2.1

theorem kemPk_pqsk_gamma_length {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms : List Move} {p : Participant} {pqsk : DY.Bytes} {idx : Nat}
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hmr : ModelRun r ms)
    (hpq : PQXDHStoredAt (runTraceMoves r ms) p { kind := .pqPrekey, sk := pqsk } idx) :
    (gamma i S g (DY.PQKem.kemPk pqsk)).length = 1568 := by
  have hinv := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hmr.2.2.1.1
  have hQ : Symbolic.Swarm.COMPOSED.CompInv.PQAt (runTraceMoves r ms) p pqsk :=
    hinv.stOK p { kind := .pqPrekey, sk := pqsk } idx hpq
  obtain ⟨_, _, hpq_eq⟩ := CompSetupSecrecy.pqAt_eq_of_no_setup hwf.1 hmr.2.1 hQ
  rw [hpq_eq]
  exact setupPublic_6_gamma_length hcompat hwf

section PrimNodes

variable {i : ExternInterpretation} {W : CliHooks} {r : Records} {S : Sem} {g : Ghost}
  {ms : List Move} {b : HwBytes}

theorem ptAvoidFull_dhPk_of_laws {sk : DY.Bytes} (hlaws : ExternCryptoLawsHold i)
    (hb : b.length < 32) (hsk : PtAvoidFull i r S g ms b sk) :
    PtAvoidFull i r S g ms b (DY.DiffieHellman.dhPk sk) := by
  intro x hx hnpt hinj hnk; unfold gamma' at hx
  rw [show DY.DiffieHellman.dhPk sk = ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)] at hx
  simp only [concretizeDhPk, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, bytes_rec_gAll] at hx
  rcases hx with rfl | hxsk
  · intro heq; have hlen := congrArg List.length heq
    change ((i x25519PublicKeySymbol [_]).getD []).length = b.length at hlen
    rw [hlaws.x25519_public_key_length] at hlen; omega
  · exact hsk x hxsk hnpt hinj hnk

theorem ptAvoidFull_dh_pack_of_laws {pk sk : DY.Bytes} (hlaws : ExternCryptoLawsHold i)
    (hb : b.length < 32) (hpk : PtAvoidFull i r S g ms b pk) (hsk : PtAvoidFull i r S g ms b sk) :
    PtAvoidFull i r S g ms b (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) := by
  intro x hx hnpt hinj hnk; unfold gamma' at hx
  rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)] at hx
  simp only [concretizeDh, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxpk | hxsk
  · intro heq; have hlen := congrArg List.length heq
    change ((i x25519AgreementSymbol [_, _]).getD []).length = b.length at hlen
    rw [hlaws.x25519_agreement_length] at hlen; omega
  · exact hpk x hxpk hnpt hinj hnk
  · exact hsk x hxsk hnpt hinj hnk

theorem ptAvoidFull_dh_of_laws {pk sk : DY.Bytes} (hlaws : ExternCryptoLawsHold i)
    (hb : b.length < 32) (hpk : PtAvoidFull i r S g ms b pk) (hsk : PtAvoidFull i r S g ms b sk) :
    PtAvoidFull i r S g ms b (DY.DiffieHellman.dh pk sk) := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq; rw [heq] at hv; simp only at hv; subst hv
    split
    · exact ptAvoidFull_dh_pack_of_laws hlaws hb hpk hsk
    · exact ptAvoidFull_dh_pack_of_laws hlaws hb
        (ptAvoidFull_dhPk_of_laws hlaws hb hsk) (memoOK_dhPk_elim hpk)
  · exact ptAvoidFull_dh_pack_of_laws hlaws hb hpk hsk

theorem ptAvoidFull_kemEncap_fst_of_hooks {pk e : DY.Bytes}
    (hhooks : HooksMatchInterpretation i W) (hb : b.length < 32)
    (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : PtAvoidFull i r S g ms b pk) (he : PtAvoidFull i r S g ms b e) :
    PtAvoidFull i r S g ms b (DY.PQKem.kemEncap pk e).1 := by
  intro x hx hnpt hinj hnk; unfold gamma' at hx
  rw [show (DY.PQKem.kemEncap pk e).1 =
        ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)] at hx
  dsimp only [concretizeKemEncap] at hx; split_ifs at hx with helen
  · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append, bytes_rec_gAll] at hx
    rcases hx with rfl | hxpk | hxe
    · intro heq; have hlen := congrArg List.length heq
      let pkV : List.Vector (BitVec 8) 1568 := ⟨(pk.rec (concretizeAll i S g)).bytes, hpk_len⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(e.rec (concretizeAll i S g)).bytes, helen⟩
      change (((i kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).take 1568).length =
        b.length at hlen
      rw [hhooks.2.2.2.2.2.1 pkV eV, Option.getD_some, hooks_encaps_take_length W pkV eV] at hlen
      omega
    · exact hpk x hxpk hnpt hinj hnk
    · exact he x hxe hnpt hinj hnk
  · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      bytes_rec_gAll] at hx
    exact hx.elim (fun h => hpk x h hnpt hinj hnk) (fun h => he x h hnpt hinj hnk)

theorem ptAvoidFull_kemEncap_snd_of_hooks {pk e : DY.Bytes}
    (hhooks : HooksMatchInterpretation i W) (hb : b.length < 32)
    (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : PtAvoidFull i r S g ms b pk) (he : PtAvoidFull i r S g ms b e) :
    PtAvoidFull i r S g ms b (DY.PQKem.kemEncap pk e).2 := by
  intro x hx hnpt hinj hnk; unfold gamma' at hx
  rw [show (DY.PQKem.kemEncap pk e).2 =
        ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)] at hx
  dsimp only [concretizeKemSS] at hx; split_ifs at hx with helen
  · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append, bytes_rec_gAll] at hx
    rcases hx with rfl | hxpk | hxe
    · intro heq; have hlen := congrArg List.length heq
      let pkV : List.Vector (BitVec 8) 1568 := ⟨(pk.rec (concretizeAll i S g)).bytes, hpk_len⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(e.rec (concretizeAll i S g)).bytes, helen⟩
      change (((i kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).drop 1568).length =
        b.length at hlen
      rw [hhooks.2.2.2.2.2.1 pkV eV, Option.getD_some, hooks_encaps_drop_length W pkV eV] at hlen
      omega
    · exact hpk x hxpk hnpt hinj hnk
    · exact he x hxe hnpt hinj hnk
  · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      bytes_rec_gAll] at hx
    exact hx.elim (fun h => hpk x h hnpt hinj hnk) (fun h => he x h hnpt hinj hnk)

theorem gamma_hmac_length (k m : DY.Bytes) :
    (gamma i S g (DY.Libsignal.TripleRatchet.hmac k m)).length = 32 := by
  rw [PtDead38.gamma_hmac]
  dsimp only [ByteSpecs.hmacWith]
  exact Common443.CompRTag.sha256With_length _ _

theorem gamma_trMsgKeys_lengths (salt seed : DY.Bytes) :
    (gamma i S g (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).cipherKey).length = 32 ∧
    16 ≤ (gamma i S g (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).iv).length := by
  unfold DY.Libsignal.TripleRatchet.trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock1
    DY.Libsignal.TripleRatchet.hkdfBlock3
  rw [gamma_hmac_length, gamma_hmac_length]
  exact ⟨rfl, by decide⟩

theorem ptAvoidFull_symEnc_of_hooks {key iv msg : DY.Bytes}
    (hhooks : HooksMatchInterpretation i W) (hb16 : b.length < 16)
    (hkey_len : (gamma i S g key).length = 32)
    (hiv_len : 16 ≤ (gamma i S g iv).length)
    (hk : PtAvoidFull i r S g ms b key)
    (hiv : PtAvoidFull i r S g ms b iv)
    (hm : PtAvoidFull i r S g ms b msg) :
    PtAvoidFull i r S g ms b (DY.SymEnc.symEnc key iv msg) := by
  intro x hx hnpt hinj hnk; unfold gamma' at hx
  rw [show DY.SymEnc.symEnc key iv msg =
        ({ key := key, iv := iv, msg := msg } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSym i) (concretizeAll i S g)] at hx
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxk | hxiv | hxm
  · intro heq; have hlen := congrArg List.length heq
    have hiv16 : ((gamma i S g iv).take 16).length = 16 := by simp [hiv_len]
    have henc := hhooks.2.1 (gamma i S g msg) (gamma i S g key)
      ((gamma i S g iv).take 16) hkey_len hiv16
    change ((i aesCbcEncryptSymbol
      [gamma i S g msg, gamma i S g key, (gamma i S g iv).take 16]).getD []).length =
      b.length at hlen
    rw [henc, Option.getD_some] at hlen
    unfold CryptoGames.LibsignalSession.aesCbcEncrypt at hlen
    rcases hvec : ((CryptoGames.CBC.cbcPkcs7EncryptOnly W.C.E (gamma i S g msg).length).enc
        (CryptoGames.HKDF.bytesToKey32 (gamma i S g key),
         CryptoGames.CBC.bytesToBlock ((gamma i S g iv).take 16))
        ⟨gamma i S g msg, rfl⟩).toList with _ | ⟨b0, rest⟩
    · have hvlen := congrArg List.length hvec
      rw [List.Vector.toList_length] at hvlen
      unfold CryptoGames.CBC.nBlocks at hvlen
      simp at hvlen
    · rw [hvec] at hlen
      simp only [List.flatMap_cons, List.length_append] at hlen
      have hb0 : (CryptoGames.CBC.blockToBytesLE b0).length = 16 := rfl
      omega
  · exact hk x hxk hnpt hinj hnk
  · exact hiv x hxiv hnpt hinj hnk
  · exact hm x hxm hnpt hinj hnk

theorem ptAvoidFull_symEnc_trMsgKeys_of_hooks {salt seed msg : DY.Bytes}
    (hhooks : HooksMatchInterpretation i W) (hb16 : b.length < 16)
    (hk : PtAvoidFull i r S g ms b (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).cipherKey)
    (hiv : PtAvoidFull i r S g ms b (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).iv)
    (hm : PtAvoidFull i r S g ms b msg) :
    PtAvoidFull i r S g ms b
      (DY.SymEnc.symEnc (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).cipherKey
        (DY.Libsignal.TripleRatchet.trMsgKeys salt seed).iv msg) := by
  obtain ⟨hk_len, hiv_len⟩ := gamma_trMsgKeys_lengths (i := i) (S := S) (g := g) salt seed
  exact ptAvoidFull_symEnc_of_hooks hhooks hb16 hk_len hiv_len hk hiv hm

theorem ptAvoidFull_randTerm_of_mem_rng36_inits_real {idx sz : Nat}
    (hb : b = ptAt 38 ∨ b = ptAt 78)
    (h : sz = 0 ∨ gamma i S g (randTerm idx sz) ∈ (rngAt 36).inits) :
    PtAvoidFull i r S g ms b (randTerm idx sz) := by
  by_cases hsz : sz = 0
  · exact ptAvoidFull_randTerm_ne (.inl hsz)
  · have hc := h.resolve_left hsz
    rw [gamma_randTerm_eq_σ idx sz hsz] at hc
    exact ptAvoidFull_randTerm_ne (.inr (mem_rng36_inits_ne_and_perm_ne hb hc).1)

end PrimNodes

section AliceAndSteps

attribute [local irreducible] setupPublic setupSecret

variable {i : ExternInterpretation} {W : CliHooks} {r : Records} {S : Sem} {g : Ghost}
  {ms : List Move} {b : HwBytes}

theorem aliceOut_fields_memoInjGt_real
    {k : Nat} {tr₁ : ExecTrace} {a : Participant} {ikA : DY.Bytes}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hk : k < 32)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, k < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, k < (Common443.Census443Defs.eventBytes e).length) :
    let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    MemoInjGt i S g k o.ikA ∧ MemoInjGt i S g k o.ikB ∧ MemoInjGt i S g k o.spk ∧
    MemoInjGt i S g k (DY.X25519.x25519Key o.spk) ∧ MemoInjGt i S g k o.keys.rk ∧
    MemoInjGt i S g k o.keys.ck ∧ MemoInjGt i S g k o.keys.pqr ∧
    MemoInjGt i S g k (randTerm (tr₁.length + 2) 32) := by
  have hNe : r.alice ≠ r.bob := hwf.1
  obtain ⟨hek_draw, hent_draw, hdhs_draw⟩ := memoInjGt_draws_of_aliceVis hk hm₀_vis
    (fun b' hb' => hrs_ek (.rng b') hb') (fun b' hb' => hrs_dhs (.rng b') hb')
  have hsec := memoInjGt_setupSecret hcompat hwf hk
  have hikA_gt : MemoInjGt i S g k ikA := hid.elim (· ▸ hsec 0) (· ▸ hsec 1)
  have hikB_pk : MemoInjGt i S g k (setupPublic r 2) := by
    rw [Common443.CompSetupSecrecy.setupPublic_2 hNe, ← Common443.CompSetupSecrecy.setupSecret_1 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 1)
  have hspk_pk : MemoInjGt i S g k (setupPublic r 4) := by
    rw [Common443.CompSetupSecrecy.setupPublic_4 hNe, ← Common443.CompSetupSecrecy.setupSecret_2 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 2)
  have hspk_key : MemoInjGt i S g k (DY.X25519.x25519Key (setupPublic r 4)) := by
    unfold DY.X25519.x25519Key
    rw [Common443.CompSetupSecrecy.setupPublic_4 hNe,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq,
      ← Common443.CompSetupSecrecy.setupSecret_2 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 2)
  have hikB_key : MemoInjGt i S g k (DY.X25519.x25519Key (setupPublic r 2)) := by
    unfold DY.X25519.x25519Key
    rw [Common443.CompSetupSecrecy.setupPublic_2 hNe,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq,
      ← Common443.CompSetupSecrecy.setupSecret_1 hNe]
    exact memoInjGt_dhPk_of_laws hlaws hk (hsec 1)
  have hpq_pk : MemoInjGt i S g k (setupPublic r 6) := by
    rw [Common443.CompSetupSecrecy.setupPublic_6 hNe, ← Common443.CompSetupSecrecy.setupSecret_4 hNe]
    exact memoInjGt_kemPk (hsec 4)
  have hpq_len : (gamma i S g (setupPublic r 6)).length = 1568 :=
    setupPublic_6_gamma_length hcompat hwf
  have hkdf := memoInjGt_pqxdhKdf_none hk
    (memoInjGt_dh_of_laws hlaws hk hspk_key hikA_gt)
    (memoInjGt_dh_of_laws hlaws hk hikB_key hek_draw)
    (memoInjGt_dh_of_laws hlaws hk hspk_key hek_draw)
    (memoInjGt_kemEncap_snd_of_hooks hhooks hk hpq_len hpq_pk hent_draw)
  exact ⟨memoInjGt_dhPk_of_laws hlaws hk hikA_gt, hikB_pk, hspk_pk, hspk_key,
    hkdf.1, hkdf.2.1, hkdf.2.2, hdhs_draw⟩

theorem ptAvoidFull_iniAliceStartState_of_aliceVis_real
    {tr₁ : ExecTrace} {a : Participant} {ikA : DY.Bytes}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb : b.length < 32)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, b.length < (Common443.Census443Defs.eventBytes e).length) :
    PtAvoidFull i r S g ms b (Comparse.serialize
      (⟨a, iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) :=
  ptAvoidFull_of_memoInjGt (Nat.le_refl _)
    (memoInjGt_iniAliceStartState_of_aliceVis_hooks
      hlaws hhooks hcompat hwf hb hid hm₀_vis hrs_ek hrs_dhs)

private theorem ptAvoidFull_aliceState_of_aliceVis
    {tr₁ : ExecTrace} {a : Participant} {ikA cks spqr : DY.Bytes} {ns : UInt32}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb : b.length < 32)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hcks : let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
      PtAvoidFull i r S g ms b (iniAliceStartState tr₁ r.bob o).cks → PtAvoidFull i r S g ms b cks)
    (hspqr : let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
      PtAvoidFull i r S g ms b (iniAliceStartState tr₁ r.bob o).spqr → PtAvoidFull i r S g ms b spqr) :
    let st0 := iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)
    PtAvoidFull i r S g ms b (Comparse.serialize
      (⟨a, { st0 with cks := cks, ns := ns, spqr := spqr }⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  obtain ⟨hikA, hikB, hspk, hspk_key, hrk, hck, hpqr, hdhs⟩ :=
    aliceOut_fields_memoInjGt_real hlaws hhooks hcompat hwf hb hid hm₀_vis hrs_ek hrs_dhs
  have hcc := memoInjGt_createChain_of_laws hlaws hb hrk hspk_key hdhs
  have lift : ∀ {t : DY.Bytes}, MemoInjGt i S g b.length t → PtAvoidFull i r S g ms b t :=
    ptAvoidFull_of_memoInjGt (Nat.le_refl _)
  exact ptAvoidFull_serialize_local_tr (lift (memoInjGt_serializedIk hikA))
    (lift (memoInjGt_serializedIk hikB)) (lift hcc.1) (lift hdhs) (hcks (lift hcc.2))
    (lift (memoInjGt_concat (memoInjGt_dhPk_of_laws hlaws hb hdhs) hrk))
    (hspqr (lift (memoInjGt_spqrInit hpqr (memoInjGt_lit i S g _ _))))
    (fun d hd => by
      simp only [iniAliceStartState, List.mem_singleton] at hd
      subst hd; exact ⟨lift hspk, lift hck⟩)

theorem ptAvoidFull_encSt_of_aliceVis_real
    {tr₁ tr₂ : ExecTrace} {a : Participant} {ikA : DY.Bytes}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent} {cl : Nat}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb : b.length < 32)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hcoin : PtAvoidFull i r S g ms b (randTerm (tr₂.length + 1) cl)) :
    PtAvoidFull i r S g ms b (Comparse.serialize
      (⟨a, encSt tr₂ (iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) :=
  ptAvoidFull_aliceState_of_aliceVis hlaws hhooks hcompat hwf hb hid hm₀_vis hrs_ek hrs_dhs
    (ptAvoidFull_kdfCk_fst hb) (fun hs => ptAvoidFull_spqrSendState hs hcoin)

theorem ptAvoidFull_encSt2_of_aliceVis_real
    {tr₁ tr₂ tr₃ : ExecTrace} {a : Participant} {ikA : DY.Bytes}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent}
    {cl₁ cl₂ : Nat}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb : b.length < 32)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hcoin₁ : PtAvoidFull i r S g ms b (randTerm (tr₂.length + 1) cl₁))
    (hcoin₂ : PtAvoidFull i r S g ms b (randTerm (tr₃.length + 1) cl₂)) :
    PtAvoidFull i r S g ms b (Comparse.serialize
      (⟨a, encSt tr₃ (encSt tr₂ (iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁) cl₂⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) :=
  ptAvoidFull_aliceState_of_aliceVis hlaws hhooks hcompat hwf hb hid hm₀_vis hrs_ek hrs_dhs
    (fun h => ptAvoidFull_kdfCk_fst hb (ptAvoidFull_kdfCk_fst hb h))
    (fun hs => ptAvoidFull_spqrSendState (ptAvoidFull_spqrSendState hs hcoin₁) hcoin₂)

private theorem ptAvoidFull_encOut_core
    (trE : ExecTrace) (st : DY.Libsignal.TripleRatchet.TRState) (cl : Nat)
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W) (hb8 : b.length < 8)
    (hmyIk : PtAvoidFull i r S g ms b st.myIk) (hpeerIk : PtAvoidFull i r S g ms b st.peerIk)
    (hdhs : PtAvoidFull i r S g ms b st.dhs) (hcks : PtAvoidFull i r S g ms b st.cks)
    (hspqr : PtAvoidFull i r S g ms b st.spqr)
    (hcoin : PtAvoidFull i r S g ms b (randTerm (trE.length + 1) cl))
    (hmsg : PtAvoidFull i r S g ms b (randTerm trE.length 32)) :
    PtAvoidFull i r S g ms b (encOut trE st cl (trE.length + 2)) := by
  have hb32 : b.length < 32 := by omega
  have hb16 : b.length < 16 := by omega
  have hkeys := ptAvoidFull_trMsgKeys hb32 (ptAvoidFull_spqrSendKey hspqr hcoin)
    (ptAvoidFull_kdfCk_snd hb32 hcks)
  have hwire : PtAvoidFull i r S g ms b (encWire trE st cl (trE.length + 2)) := by
    unfold encWire; rw [encSalt_self]
    exact ptAvoidFull_trWireMsg (ptAvoidFull_dhPk_of_laws hlaws hb32 hdhs)
      (ptAvoidFull_symEnc_trMsgKeys_of_hooks hhooks hb16 hkeys.1 hkeys.2.2 hmsg)
      (ptAvoidFull_spqrSendMsg hspqr hcoin)
  unfold encOut; refine ptAvoidFull_concat hwire ?_; unfold encMac; rw [encSalt_self]
  exact ptAvoidFull_computeMac hb8 hkeys.2.1 hmyIk hpeerIk hwire

theorem ptAvoidFull_encOut_iniAliceStartState_real
    (tr₁ tr₂ : ExecTrace) (pB : Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (cl : Nat)
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W) (hb8 : b.length < 8)
    (hikA : MemoInjGt i S g b.length o.ikA) (hikB : MemoInjGt i S g b.length o.ikB)
    (hspk_key : MemoInjGt i S g b.length (DY.X25519.x25519Key o.spk))
    (hrk : MemoInjGt i S g b.length o.keys.rk) (hpqr : MemoInjGt i S g b.length o.keys.pqr)
    (hdhsA : MemoInjGt i S g b.length (randTerm (tr₁.length + 2) 32))
    (hcoin : PtAvoidFull i r S g ms b (randTerm (tr₂.length + 1) cl))
    (hmsg : PtAvoidFull i r S g ms b (randTerm tr₂.length 32)) :
    PtAvoidFull i r S g ms b (encOut tr₂ (iniAliceStartState tr₁ pB o) cl (tr₂.length + 2)) := by
  have hb32 : b.length < 32 := by omega
  have hcc := memoInjGt_createChain_of_laws hlaws hb32 hrk hspk_key hdhsA
  have lift : ∀ {t : DY.Bytes}, MemoInjGt i S g b.length t → PtAvoidFull i r S g ms b t :=
    ptAvoidFull_of_memoInjGt (Nat.le_refl _)
  exact ptAvoidFull_encOut_core tr₂ (iniAliceStartState tr₁ pB o) cl hlaws hhooks hb8
    (lift (memoInjGt_serializedIk hikA)) (lift (memoInjGt_serializedIk hikB)) (lift hdhsA)
    (lift hcc.2) (lift (memoInjGt_spqrInit hpqr (memoInjGt_lit i S g _ _))) hcoin hmsg

theorem ptAvoidFull_encOut_of_aliceVis_real
    {tr₁ tr₂ : ExecTrace} {a : Participant} {ikA : DY.Bytes}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent} {cl : Nat}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb : b = ptAt 38 ∨ b = ptAt 78)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, b.length < (Common443.Census443Defs.eventBytes e).length)
    (hcoin : PtAvoidFull i r S g ms b (randTerm (tr₂.length + 1) cl))
    (hpt_pin : gamma i S g (randTerm tr₂.length 32) = ptAt 35) :
    PtAvoidFull i r S g ms b (encOut tr₂ (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
      cl (tr₂.length + 2)) := by
  obtain ⟨_, hb8, hb32⟩ := ptAt38_or_ptAt78_len hb
  obtain ⟨hikA, hikB, _, hspk_key, hrk, _, hpqr, hdhs⟩ :=
    aliceOut_fields_memoInjGt_real hlaws hhooks hcompat hwf hb32 hid hm₀_vis hrs_ek hrs_dhs
  exact ptAvoidFull_encOut_iniAliceStartState_real tr₁ tr₂ r.bob _ cl hlaws hhooks hb8
    hikA hikB hspk_key hrk hpqr hdhs hcoin (ptAvoidFull_randTerm_ne (.inr (by
      rw [← gamma_randTerm_eq_σ (i := i) (S := S) tr₂.length 32 (by decide), hpt_pin,
        ptAt35_eq_compAesPt1]
      exact compAesPt1_ne_pt38_pt78 hb)))

theorem ptAvoidFull_encOut_iniAliceStartState_pt78_real
    {tr₁ tr₃ : ExecTrace} {a : Participant} {ikA : DY.Bytes}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent} {cl₂ : Nat}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, (ptAt 78).length < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, (ptAt 78).length < (Common443.Census443Defs.eventBytes e).length)
    (hcoin₂ : PtAvoidFull i r S g ms (ptAt 78) (randTerm (tr₃.length + 1) cl₂))
    (hpt_pin : gamma i S g (randTerm tr₃.length 32) = ptAt 38) :
    PtAvoidFull i r S g ms (ptAt 78) (encOut tr₃ (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
      cl₂ (tr₃.length + 2)) := by
  obtain ⟨_, hb8, hb32⟩ := ptAt38_or_ptAt78_len (.inr rfl)
  obtain ⟨hikA, hikB, _, hspk_key, hrk, _, hpqr, hdhs⟩ :=
    aliceOut_fields_memoInjGt_real hlaws hhooks hcompat hwf hb32 hid hm₀_vis hrs_ek hrs_dhs
  exact ptAvoidFull_encOut_iniAliceStartState_real tr₁ tr₃ r.bob _ cl₂ hlaws hhooks hb8
    hikA hikB hspk_key hrk hpqr hdhs hcoin₂ (ptAvoidFull_randTerm_ne (.inr (by
      rw [← gamma_randTerm_eq_σ (i := i) (S := S) tr₃.length 32 (by decide), hpt_pin,
        PtDead78.ptAt38_eq_compAesPt2]
      exact PtDead78.compAesPt2_ne_pt78)))

theorem ptAvoidFull_encOut2_of_aliceVis_pt78_real
    {tr₁ tr₂ tr₃ : ExecTrace} {a : Participant} {ikA : DY.Bytes}
    {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent}
    {cl₁ cl₂ : Nat}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr₁ (iniAliceStartTr tr₁ a r.bob
        (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb_h))
    (hrs_ek : ∀ e ∈ rs.take 1, (ptAt 78).length < (Common443.Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, (ptAt 78).length < (Common443.Census443Defs.eventBytes e).length)
    (hcoin₁ : PtAvoidFull i r S g ms (ptAt 78) (randTerm (tr₂.length + 1) cl₁))
    (hcoin₂ : PtAvoidFull i r S g ms (ptAt 78) (randTerm (tr₃.length + 1) cl₂))
    (hpt_pin : gamma i S g (randTerm tr₃.length 32) = ptAt 38) :
    PtAvoidFull i r S g ms (ptAt 78) (encOut tr₃ (encSt tr₂ (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁)
      cl₂ (tr₃.length + 2)) := by
  obtain ⟨_, hb8, hb32⟩ := ptAt38_or_ptAt78_len (.inr rfl)
  obtain ⟨hikA, hikB, _, hspk_key, hrk, _, hpqr, hdhs⟩ :=
    aliceOut_fields_memoInjGt_real hlaws hhooks hcompat hwf hb32 hid hm₀_vis hrs_ek hrs_dhs
  have hcc := memoInjGt_createChain_of_laws hlaws hb32 hrk hspk_key hdhs
  have lift : ∀ {t : DY.Bytes},
      MemoInjGt i S g (ptAt 78).length t → PtAvoidFull i r S g ms (ptAt 78) t :=
    ptAvoidFull_of_memoInjGt (Nat.le_refl _)
  exact ptAvoidFull_encOut_core tr₃ _ cl₂ hlaws hhooks hb8
    (lift (memoInjGt_serializedIk hikA)) (lift (memoInjGt_serializedIk hikB)) (lift hdhs)
    (ptAvoidFull_kdfCk_fst hb32 (lift hcc.2))
    (ptAvoidFull_spqrSendState (lift (memoInjGt_spqrInit hpqr (memoInjGt_lit i S g _ _))) hcoin₁)
    hcoin₂ (ptAvoidFull_randTerm_ne (.inr (by
      rw [← gamma_randTerm_eq_σ (i := i) (S := S) tr₃.length 32 (by decide), hpt_pin,
        PtDead78.ptAt38_eq_compAesPt2]
      exact PtDead78.compAesPt2_ne_pt78)))

theorem runPKIGood_of_no_setup_real (hlaws : ExternCryptoLawsHold i)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb : b.length < 32)
    (hns : ∀ m ∈ ms, m.isSetup = false) :
    RunPKIGood i r S g ms b (runTraceMoves r ms) := by
  intro p ik vk hon j hev
  have h0 := noNewNonMovePQEv_runTrace r ms hns _ j rfl hev
  have hpk : ∀ t, (t, 32) ∈ setupRandomsAt r →
      PtAvoidFull i r S g ms b (DY.DiffieHellman.dhPk (randTerm t 32)) :=
    fun t ht => ptAvoidFull_of_memoInjGt (Nat.le_refl _)
      (memoInjGt_dhPk_of_laws hlaws hb (memoInjGt_setup_randTerm hcompat hwf hb ht))
  rcases setupTrace_eventLoggedAt_cases hwf.1 h0 with
    ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq⟩
  · injection heq with _ hik; rw [hik, Common443.CompSetupSecrecy.setupPublic_0 hwf.1]
    exact hpk 0 (by rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1]; simp)
  · injection heq with _ hik; rw [hik, Common443.CompSetupSecrecy.setupPublic_2 hwf.1]
    exact hpk 5 (by rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1]; simp)
  all_goals cases heq

theorem ptAvoidFull_bobAgreement_keys_real
    {ikB spk pqsk : DY.Bytes} {opk : Option DY.Bytes} {ikA ek ct : DY.Bytes}
    {keys : DY.Libsignal.PQXDH.HandshakeKeys}
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hb32 : b.length < 32) (hpq_len : (gamma i S g (DY.PQKem.kemPk pqsk)).length = 1568)
    (hikB : PtAvoidFull i r S g ms b ikB) (hspk : PtAvoidFull i r S g ms b spk)
    (hpqsk : PtAvoidFull i r S g ms b pqsk)
    (hopk : ∀ o, opk = some o → PtAvoidFull i r S g ms b o)
    (hikA : PtAvoidFull i r S g ms b ikA) (hek : PtAvoidFull i r S g ms b ek)
    (hct : PtAvoidFull i r S g ms b ct)
    (hagree : DY.Libsignal.PQXDH.bobAgreement ikB spk pqsk opk ikA ek ct = some keys) :
    PtAvoidFull i r S g ms b keys.rk ∧
    PtAvoidFull i r S g ms b keys.ck ∧
    PtAvoidFull i r S g ms b keys.pqr := by
  unfold DY.Libsignal.PQXDH.bobAgreement at hagree
  simp only [Pure.pure, Option.some.injEq] at hagree
  have hss : PtAvoidFull i r S g ms b
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD
        (DY.PQKem.kemRejKey pqsk ct)) := by
    cases hdec : DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct) with
    | none => exact ptAvoidFull_kemRejKey hpqsk hct
    | some ss =>
      obtain ⟨e, hct_eq, rfl⟩ := CompTermAlgebra.kemDecap_eq_some_iff.mp hdec
      rw [hct_eq] at hct
      have hce := ptAvoidFull_kemEncap_fst_elim (i := i) (r := r) (S := S) (g := g) (ms := ms)
        (b := b) (c := { pk := DY.PQKem.kemPk pqsk, entropy := e }) hct
      exact ptAvoidFull_kemEncap_snd_of_hooks hhooks hb32 hpq_len hce.1 hce.2
  have hag : ∀ {pk sk : DY.Bytes}, PtAvoidFull i r S g ms b pk → PtAvoidFull i r S g ms b sk →
      PtAvoidFull i r S g ms b (DY.Libsignal.PQXDH.agree pk sk) :=
    fun hpk hsk => ptAvoidFull_dh_of_laws hlaws hb32 (ptAvoidFull_x25519Key hpk) hsk
  have hdh4 : ∀ d, opk.map (fun x => DY.Libsignal.PQXDH.agree ek x) = some d →
      PtAvoidFull i r S g ms b d := by
    intro d hd; cases hopk_eq : opk with
    | none => rw [hopk_eq] at hd; cases hd
    | some o =>
      rw [hopk_eq, Option.map_some, Option.some.injEq] at hd
      subst hd; exact hag hek (hopk o hopk_eq)
  rw [← hagree]
  exact ptAvoidFull_pqxdhKdf hb32
    (ptAvoidFull_pqxdhIkm (hag hikA hspk) (hag hek hikB) (hag hek hspk) hdh4 hss)

theorem stepOK_registerIdentity_real (hlaws : ExternCryptoLawsHold i)
    (hb : b.length < 32) (hrs : RunRandSafe g b (runTraceMoves r ms)) :
    StepOK i r S g ms b 1 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg
  refine (?_ : CompTrace.Preserves (UpTo (runTraceMoves r ms) (BaseGood i r S g ms b))
    (DY.Libsignal.PQXDH.registerIdentity inp)) trPre (fun _ => hg) hle
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine CompTrace.Preserves.bind (Preserves.upTo (CompTrace.Preserves.requireTracePredicate _)) fun _ =>
    upTo_genRand_bind 32 (fun tr h => baseGood_append_rnd tr 32 h) fun tr hat => ?_
  have hik := ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hat
  exact Preserves.upTo (CompTrace.Preserves.bind (preserves_logPQ_baseGood _) fun _ =>
    CompTrace.Preserves.bind (preserves_send_baseGood (ptAvoidFull_dhPk_of_laws hlaws hb hik)) fun _ =>
      CompTrace.Preserves.bind (preserves_send_baseGood (ptAvoidFull_vk hik)) fun _ =>
        preserves_storePQ_baseGood _ _)

theorem stepOK_genOneTimePrekey_real (hlaws : ExternCryptoLawsHold i)
    (hb : b.length < 32) (hrs : RunRandSafe g b (runTraceMoves r ms)) :
    StepOK i r S g ms b 5 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg
  refine (?_ : CompTrace.Preserves (UpTo (runTraceMoves r ms) (BaseGood i r S g ms b))
    (DY.Libsignal.PQXDH.genOneTimePrekey inp)) trPre (fun _ => hg) hle
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine upTo_genRand_bind 32 (fun tr h => baseGood_append_rnd tr 32 h) fun tr hat => ?_
  have hopk := ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hat
  exact Preserves.upTo (CompTrace.Preserves.bind (preserves_logPQ_baseGood _) fun _ =>
    CompTrace.Preserves.bind (preserves_storePQ_baseGood _ _) fun _ =>
      CompTrace.Preserves.bind (preserves_send_baseGood (ptAvoidFull_dhPk_of_laws hlaws hb hopk)) fun _ =>
        CompTrace.Preserves.pure _)

theorem stepOK_genSignedPrekey_real (hlaws : ExternCryptoLawsHold i)
    (hb : b.length < 32) (hsec : RunPQSecretsGood i r S g ms b (runTraceMoves r ms))
    (hrs : RunRandSafe g b (runTraceMoves r ms)) :
    StepOK i r S g ms b 3 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg; rcases inp with ⟨p, idx⟩
  have hpre : trPre ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ trPre) hle
  refine (?_ : UpTo (runTraceMoves r ms) (BaseGood i r S g ms b)
    ((DY.Libsignal.PQXDH.genSignedPrekey p idx).run trPre).2.val) hle
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine CompTrace.bind_getKey_at p idx .identity trPre (fun _ => hg) fun ik hik => ?_
  have hikG : PtAvoidFull i r S g ms b ik := hsec p _ idx (pqxdhStoredAt_mono hpre hik)
  refine upTo_genRand_bind 32 (fun tr h => baseGood_append_rnd tr 32 h) (fun tr hat => ?_) trPre (fun _ => hg)
  refine upTo_genRand_bind 64 (fun tr h => baseGood_append_rnd tr 64 h) fun tr' hat' => ?_
  have hpk := ptAvoidFull_dhPk_of_laws hlaws hb
    (ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hat)
  have hnon := ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hat'
  exact Preserves.upTo (CompTrace.Preserves.bind (preserves_logPQ_baseGood _) fun _ =>
    CompTrace.Preserves.bind (preserves_storePQ_baseGood _ _) fun _ =>
      CompTrace.Preserves.bind (preserves_send_baseGood hpk) fun _ =>
        CompTrace.Preserves.bind (preserves_send_baseGood (ptAvoidFull_sign hikG hnon (ptAvoidFull_encodeEC hpk)))
          fun _ => CompTrace.Preserves.pure _)

theorem stepOK_genPQPrekey_real
    (hsec : RunPQSecretsGood i r S g ms b (runTraceMoves r ms))
    (hrs : RunRandSafe g b (runTraceMoves r ms)) :
    StepOK i r S g ms b 4 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg; rcases inp with ⟨p, idx⟩
  have hpre : trPre ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ trPre) hle
  refine (?_ : UpTo (runTraceMoves r ms) (BaseGood i r S g ms b)
    ((DY.Libsignal.PQXDH.genPQPrekey p idx).run trPre).2.val) hle
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine CompTrace.bind_getKey_at p idx .identity trPre (fun _ => hg) fun ik hik => ?_
  have hikG : PtAvoidFull i r S g ms b ik := hsec p _ idx (pqxdhStoredAt_mono hpre hik)
  refine upTo_genRand_bind 64 (fun tr h => baseGood_append_rnd tr 64 h) (fun tr hat => ?_) trPre (fun _ => hg)
  refine upTo_genRand_bind 64 (fun tr h => baseGood_append_rnd tr 64 h) fun tr' hat' => ?_
  have hpk := ptAvoidFull_kemPk (ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hat)
  have hnon := ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hat'
  exact Preserves.upTo (CompTrace.Preserves.bind (preserves_logPQ_baseGood _) fun _ =>
    CompTrace.Preserves.bind (preserves_storePQ_baseGood _ _) fun _ =>
      CompTrace.Preserves.bind (preserves_send_baseGood hpk) fun _ =>
        CompTrace.Preserves.bind (preserves_send_baseGood (ptAvoidFull_sign hikG hnon (ptAvoidFull_encodeKEM hpk)))
          fun _ => CompTrace.Preserves.pure _)

theorem stepOK_aliceStart_real
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hmr : ModelRun r ms) (hcompat : Compat i r S g) (hwf : RecordsWF r)
    (hnoleak : ∀ v ∈ runVis r ms, v.kind ≠ .leak) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hb : b.length < 32) (hrs : RunRandSafe g b (runTraceMoves r ms)) :
    StepOK i r S g ms b 6 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg; rcases inp with ⟨a, bb, idIdx, regIdx, bh⟩
  have hpre : trPre ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ trPre) hle
  refine (?_ : UpTo (runTraceMoves r ms) (BaseGood i r S g ms b)
    ((DY.Libsignal.Composed.aliceStart a bb idIdx regIdx bh).run trPre).2.val) hle
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine CompTrace.bind_aliceHandshake_at a bb idIdx regIdx bh trPre
    (fun _ => hg) (fun _ => baseGood_append_rnd trPre 32 hg) ?_
  intro ikA ikB vkB spk spkSig pqpk pqpkSig opk honest _ hregB _ hspkSig hpq hpqSig hv1 hv2 _ _ _ hle2
  have h2 := Trace.le_trans _ _ _ (XplSteps.xrun_le _ _) hle2
  have h1 : trPre.append (RndE 32) ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (Trace.append_le _ _) h2
  obtain ⟨_, _, _, _, _, _, hpq_pin⟩ :=
    PtPrefixInv78a.bundle_pin_of_reachable hwf.1 hmr.2.1 hmr.2.2.1.1 hnoleak hnb
      (CompTrace.eventLoggedAt_mono hpre hregB) (hspkSig.mono hpre) (hpqSig.mono hpre) hv1 hv2
  have hpq_len : (gamma i S g pqpk).length = 1568 := by
    rw [hpq_pin]; exact setupPublic_6_gamma_length hcompat hwf
  have hekPk := ptAvoidFull_dhPk_of_laws hlaws hb
    (ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs
      (randAt_mono h1 (randAt_here trPre 32)))
  have he := ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs
    (randAt_mono h2 (randAt_here (trPre.append (RndE 32)) 32))
  have hct := ptAvoidFull_kemEncap_fst_of_hooks hhooks hb hpq_len (hg pqpk hpq.baseAttackerKnows) he
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq] at hct
  have hg2 : BaseGood i r S g ms b ((trPre.append (RndE 32)).append (RndE 32)) :=
    baseGood_append_rnd _ 32 (baseGood_append_rnd trPre 32 hg)
  revert hle2
  refine upTo_genRand_bind 32 (fun tr h => baseGood_append_rnd tr 32 h) (fun tr _ => ?_) _ (fun _ => hg2)
  refine Preserves.upTo ?_; split; dsimp only [aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
  exact CompTrace.Preserves.bind (preserves_send_baseGood hekPk) fun _ =>
    CompTrace.Preserves.bind (preserves_send_baseGood hct) fun _ =>
      CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun _ =>
        CompTrace.Preserves.bind (preserves_logPQ_baseGood _) fun _ =>
          CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
            CompTrace.Preserves.bind (preserves_logC_baseGood _) fun _ => preserves_storeTR_baseGood _ _

theorem stepOK_bobStart_real
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hmr : ModelRun r ms) (hcompat : Compat i r S g) (hwf : RecordsWF r)
    (hb : b.length < 8) (hsec : RunPQSecretsGood i r S g ms b (runTraceMoves r ms))
    (hpki : RunPKIGood i r S g ms b (runTraceMoves r ms)) :
    StepOK i r S g ms b 7 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg; rcases inp with ⟨bb, a, kh, regIdxA, mh, pqIdx, spqrIdx⟩
  have hpre : trPre ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ trPre) hle
  have hb32 : b.length < 32 := Nat.lt_of_lt_of_le hb (by decide)
  show BaseGood i r S g ms b ((DY.Libsignal.Composed.bobStart bb a kh regIdxA mh pqIdx spqrIdx).run trPre).2.val
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.Composed.bobStart_eq_inline]
  refine CompTrace.bind_bobHandshake_at bb a kh regIdxA _ _ trPre hg ?_
  intro ikB spkSk pqsk opkSk ikA vkA ek ct honest keys hik hspk hpqS hopk hreg hek hct _ hagree
  have hikB : PtAvoidFull i r S g ms b ikB := hsec bb _ _ (pqxdhStoredAt_mono hpre hik)
  have hspkG : PtAvoidFull i r S g ms b spkSk := hsec bb _ _ (pqxdhStoredAt_mono hpre hspk)
  have hopkG : ∀ o, opkSk = some o → PtAvoidFull i r S g ms b o := by
    intro o ho; rcases hopk with ⟨_, hn⟩ | ⟨idx, o', _, ho', hst⟩ <;> [rw [hn] at ho; rw [ho'] at ho] <;> cases ho
    exact hsec bb _ _ (pqxdhStoredAt_mono hpre hst)
  have hikA : PtAvoidFull i r S g ms b ikA := hpki a ikA vkA honest regIdxA (CompTrace.eventLoggedAt_mono hpre hreg)
  have hekG : PtAvoidFull i r S g ms b ek := ptAvoidFull_of_attackerKnows_le hpre hg (NetMsgAt.attackerKnows hek)
  have hctG : PtAvoidFull i r S g ms b ct := ptAvoidFull_of_attackerKnows_le hpre hg (NetMsgAt.attackerKnows hct)
  have hpq_run := pqxdhStoredAt_mono hpre hpqS
  have hpqskG : PtAvoidFull i r S g ms b pqsk := hsec bb _ _ hpq_run
  have hpq_len := kemPk_pqsk_gamma_length hcompat hwf hmr hpq_run
  have hpqr : PtAvoidFull i r S g ms b keys.pqr :=
    (ptAvoidFull_bobAgreement_keys_real hlaws hhooks hb32 hpq_len
      hikB hspkG hpqskG hopkG hikA hekG hctG hagree).2.2
  have hinit : PtAvoidFull i r S g ms b (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A) :=
    ptAvoidFull_spqrInit hpqr (ptAvoidFull_literalToBytes _)
  dsimp only
  refine bind_receiveSignalMsg_ak mh.msg trPre hg fun msg hmsg => ?_
  have hpq : PtAvoidFull i r S g ms b msg.pqRatchet := ptAvoidFull_of_attackerKnows_le hpre hg hmsg
  refine preserves_ensureReceiverChain_bind _ msg.ratchetKey (fun tr h => baseGood_append_rnd tr 32 h)
    (fun x hx => ?_) trPre hg
  rcases x with ⟨st', c, ratcheted⟩; dsimp only at hx ⊢
  rcases hcons : DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
  · exact CompTrace.Preserves.failure
  rcases hrecv : DY.Spqr.spqrRecv st'.spqr msg.pqRatchet spqrIdx with _ | ⟨spqr', kk⟩
  · exact CompTrace.Preserves.failure
  have hkey : PtAvoidFull i r S g ms b kk := ptAvoidFull_spqrRecvKey_of hrecv (by rw [hx]; exact hinit) hpq
  dsimp only
  refine CompTrace.Preserves.bind (preserves_send_baseGood hkey) fun _ =>
    CompTrace.Preserves.bind (CompTrace.Preserves.receiveMessage _) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
  split <;> [refine CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ =>
    CompTrace.Preserves.bind (preserves_logPQ_baseGood _) fun _ => ?_; skip] <;>
  (refine CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun _ =>
    CompTrace.Preserves.bind (preserves_logPQ_baseGood _) fun _ => ?_;
   split <;> [refine CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
     CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ => ?_; skip] <;>
   exact CompTrace.Preserves.bind (preserves_logC_baseGood _) fun _ =>
     CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun _ =>
       CompTrace.Preserves.bind (preserves_logSkippedKeys_baseGood _ _ _ _ _ _ _) fun _ =>
         CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
           preserves_logMessageKeyAndStore_baseGood _ _ _ _ _ _ _ _ _)

theorem stepOK_messageEncrypt_real
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hb : b.length < 8) (hst : RunTRStatesGood i r S g ms b (runTraceMoves r ms))
    (hrs : RunRandSafe g b (runTraceMoves r ms)) :
    StepOK i r S g ms b 8 := by
  have hb16 : b.length < 16 := by omega
  have hb32 : b.length < 32 := by omega
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg; rcases inp with ⟨me, stIdx, coinsLen, pqIdx⟩
  have hpre : trPre ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ trPre) hle
  refine (?_ : UpTo (runTraceMoves r ms) (BaseGood i r S g ms b)
    ((DY.Libsignal.TripleRatchet.messageEncrypt me stIdx coinsLen pqIdx).run trPre).2.val) hle
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine CompTrace.bind_getLocalState_tr_at me stIdx trPre (fun _ => hg) fun st hstS => ?_
  have hG := hst me st stIdx (trStateStoredAt_mono hpre hstS)
  refine CompTrace.Preserves.bind (Preserves.upTo (CompTrace.Preserves.guardP _)) (fun _ => ?_) trPre (fun _ => hg)
  refine upTo_genRand_bind 32 (fun tr h => baseGood_append_rnd tr 32 h) fun trm hatm => ?_
  refine upTo_genRand_bind coinsLen (fun tr h => baseGood_append_rnd tr coinsLen h) fun trc hatc => ?_
  have hcoins := ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hatc
  have hspqr := hG.2.2.2.2.2.2.1
  have hkey := ptAvoidFull_spqrSendKey hspqr hcoins
  have hpqMsg := ptAvoidFull_spqrSendMsg hspqr hcoins
  rcases hsend : DY.Spqr.spqrSend st.spqr (mkRand trc.length coinsLen) with ⟨spqr', kk, pqMsg⟩
  rw [hsend] at hkey hpqMsg; dsimp only at hkey hpqMsg ⊢
  refine CompTrace.Preserves.bind (Preserves.upTo (preserves_send_baseGood hkey)) fun _ => ?_
  have hseed := ptAvoidFull_kdfCk_snd hb32 hG.2.2.2.2.1
  rcases hkdf : DY.Libsignal.TripleRatchet.kdfCk st.cks with ⟨ck', seed⟩
  rw [hkdf] at hseed; dsimp only at hseed ⊢
  refine upTo_receiveMessage_bind pqIdx fun pqSalt tr htr hgood hak => ?_
  have hkeys := ptAvoidFull_trMsgKeys hb32 (ptAvoidFull_of_attackerKnows_le htr hgood hak) hseed
  have hmsg := ptAvoidFull_mkRand_of_runRandSafe (i := i) (r := r) (S := S) (ms := ms) hrs hatm
  have hct := ptAvoidFull_symEnc_trMsgKeys_of_hooks hhooks hb16 hkeys.1 hkeys.2.2 hmsg
  have hdhs := ptAvoidFull_dhPk_of_laws hlaws hb32 hG.2.2.2.1
  refine Preserves.upTo ?_ tr (fun _ => hgood)
  exact CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
    CompTrace.Preserves.bind (preserves_logMessageKeyAndStore_baseGood _ _ _ _ _ _ _ _ _) fun _ =>
      preserves_send_baseGood (ptAvoidFull_concat (ptAvoidFull_trWireMsg hdhs hct hpqMsg)
        (ptAvoidFull_computeMac hb hkeys.2.1 hG.1 hG.2.1 (ptAvoidFull_trWireMsg hdhs hct hpqMsg)))

theorem stepOK_messageDecrypt_real
    (hst : RunTRStatesGood i r S g ms b (runTraceMoves r ms)) :
    StepOK i r S g ms b 10 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg; rcases inp with ⟨me, stIdx, msgIdx, pqIdx, spqrIdx⟩
  have hpre : trPre ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ trPre) hle
  show BaseGood i r S g ms b
    ((DY.Libsignal.TripleRatchet.messageDecrypt me stIdx msgIdx pqIdx spqrIdx).run trPre).2.val
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine CompTrace.bind_getLocalState_tr_at me stIdx trPre hg fun st hstS => ?_
  have hG := hst me st stIdx (trStateStoredAt_mono hpre hstS)
  refine bind_receiveSignalMsg_ak msgIdx trPre hg fun msg hmsg => ?_
  have hpq : PtAvoidFull i r S g ms b msg.pqRatchet := ptAvoidFull_of_attackerKnows_le hpre hg hmsg
  refine preserves_ensureReceiverChain_bind st msg.ratchetKey (fun tr h => baseGood_append_rnd tr 32 h)
    (fun x hx => ?_) trPre hg
  rcases x with ⟨st', c, ratcheted⟩; dsimp only at hx ⊢
  rcases hcons : DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
  · exact CompTrace.Preserves.failure
  rcases hrecv : DY.Spqr.spqrRecv st'.spqr msg.pqRatchet spqrIdx with _ | ⟨spqr', kk⟩
  · exact CompTrace.Preserves.failure
  have hkey : PtAvoidFull i r S g ms b kk := ptAvoidFull_spqrRecvKey_of hrecv (by rw [hx]; exact hG.2.2.2.2.2.2.1) hpq
  dsimp only
  refine CompTrace.Preserves.bind (preserves_send_baseGood hkey) fun _ =>
    CompTrace.Preserves.bind (CompTrace.Preserves.receiveMessage _) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
  split
  · exact CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
      CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
        CompTrace.Preserves.bind (preserves_logSkippedKeys_baseGood _ _ _ _ _ _ _) fun _ =>
          CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
            preserves_logMessageKeyAndStore_baseGood _ _ _ _ _ _ _ _ _
  · exact CompTrace.Preserves.bind (preserves_logSkippedKeys_baseGood _ _ _ _ _ _ _) fun _ =>
      CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
        preserves_logMessageKeyAndStore_baseGood _ _ _ _ _ _ _ _ _

theorem stepOK_messageDecryptSkipped_real
    (hst : RunTRStatesGood i r S g ms b (runTraceMoves r ms)) :
    StepOK i r S g ms b 11 := by
  rintro trPre ⟨⟨k, hk'⟩, inp⟩ rfl _ _ hle hg; rcases inp with ⟨me, stIdx, msgIdx, skIdx, pqIdx, spqrIdx⟩
  have hpre : trPre ≤ runTraceMoves r ms := Trace.le_trans _ _ _ (XplSteps.xrun_le _ trPre) hle
  show BaseGood i r S g ms b
    ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stIdx msgIdx skIdx pqIdx spqrIdx).run trPre).2.val
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine CompTrace.bind_getLocalState_tr_at me stIdx trPre hg fun st hstS => ?_
  have hG := hst me st stIdx (trStateStoredAt_mono hpre hstS)
  refine bind_receiveSignalMsg_ak msgIdx trPre hg fun msg hmsg => ?_
  have hpq : PtAvoidFull i r S g ms b msg.pqRatchet := ptAvoidFull_of_attackerKnows_le hpre hg hmsg
  refine CompTrace.Preserves.bind (CompTrace.Preserves.getEntry _) (fun _ => ?_) trPre hg
  split
  · refine CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.guardTrace _) fun _ => ?_
    rcases hrecv : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrIdx with _ | ⟨spqr', kk⟩
    · exact CompTrace.Preserves.failure
    have hkey : PtAvoidFull i r S g ms b kk := ptAvoidFull_spqrRecvKey_of hrecv hG.2.2.2.2.2.2.1 hpq
    dsimp only
    exact CompTrace.Preserves.bind (preserves_send_baseGood hkey) fun _ =>
      CompTrace.Preserves.bind (CompTrace.Preserves.receiveMessage _) fun _ =>
        CompTrace.Preserves.bind (CompTrace.Preserves.verifyMacAndDecrypt _ _ _ _) fun _ =>
          CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
            CompTrace.Preserves.bind (preserves_logTR_baseGood _) fun _ =>
              preserves_logMessageKeyAndStore_baseGood _ _ _ _ _ _ _ _ _
  · exact CompTrace.Preserves.failure

theorem hbase_of_runFacts_no_leak_real
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hmr : ModelRun r ms) (hcompat : Compat i r S g) (hwf : RecordsWF r)
    (hb : b = ptAt 38 ∨ b = ptAt 78)
    (hst : ∀ ls ∈ storedStates r (runTraceMoves r ms), PtAvoidFull i r S g ms b (Comparse.serialize ls))
    (hsks : NoSKS (runTraceMoves r ms))
    (hnoleak : ∀ v ∈ runVis r ms, v.kind ≠ .leak)
    (hnb : Common443.CompSetupSecrecy.NoBrk r ms)
    (hrs : RunRandSafe g b (runTraceMoves r ms)) :
    ∀ u : DY.Bytes, (runTraceMoves r ms).BaseAttackerKnows u → PtAvoidFull i r S g ms b u := by
  obtain ⟨_, hb8, hb32⟩ := ptAt38_or_ptAt78_len hb
  have htr : RunTRStatesGood i r S g ms b (runTraceMoves r ms) :=
    runTRStatesGood_of_storedStates hst
      (fun _ _ _ hat => mem_storedStates_of_storedAt (setupTrace_le_runTrace' r ms) hat)
  have hsec : RunPQSecretsGood i r S g ms b (runTraceMoves r ms) :=
    runPQSecretsGood_of_no_setup hcompat hwf hb32 hmr
  have hpki : RunPKIGood i r S g ms b (runTraceMoves r ms) :=
    runPKIGood_of_no_setup_real hlaws hcompat hwf hb32 hmr.2.1
  have hsk : RunSkippedGood i r S g ms b (runTraceMoves r ms) := runSkippedGood_of_noSKS hsks
  refine hbase_of_openSteps hmr (fun k hk0 hk2 hk9 hk19 hk20 => ?_)
  match k with
  | 0 => exact absurd rfl hk0
  | 1 => exact stepOK_registerIdentity_real hlaws hb32 hrs
  | 2 => exact absurd rfl hk2
  | 3 => exact stepOK_genSignedPrekey_real hlaws hb32 hsec hrs
  | 4 => exact stepOK_genPQPrekey_real hsec hrs
  | 5 => exact stepOK_genOneTimePrekey_real hlaws hb32 hrs
  | 6 => exact stepOK_aliceStart_real hlaws hhooks hmr hcompat hwf hnoleak hnb hb32 hrs
  | 7 => exact stepOK_bobStart_real hlaws hhooks hmr hcompat hwf hb8 hsec hpki
  | 8 => exact stepOK_messageEncrypt_real hlaws hhooks hb8 htr hrs
  | 9 => exact absurd rfl hk9
  | 10 => exact stepOK_messageDecrypt_real htr
  | 11 => exact stepOK_messageDecryptSkipped_real htr
  | 12 => exact stepOK_exposeKey_of_run htr
  | 13 => exact stepOK_exposeSpqr_of_run htr
  | 14 => exact stepOK_exposeSkipped_of_run hsk
  | 15 => exact stepOK_compromiseIK_of_run hsec
  | 16 => exact stepOK_compromiseSPK_of_run hsec
  | 17 => exact stepOK_compromisePQSPK_of_run hsec
  | 18 => exact stepOK_compromiseOPK_of_run hsec
  | 19 => exact absurd rfl hk19
  | 20 => exact absurd rfl hk20
  | 21 => exact stepOK_invertDH_of_run hnb.1
  | 22 => exact stepOK_invertKEM_of_run hnb.2
  | k + 23 => intro _ input hk; have hlt := input.1.2; rw [hk] at hlt; omega

theorem ptAvoidFull_createChain_real {rk pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold i) (hb : b.length < 32)
    (hrk : PtAvoidFull i r S g ms b rk)
    (hpk : PtAvoidFull i r S g ms b (DY.X25519.x25519Key pk))
    (hsk : PtAvoidFull i r S g ms b sk) :
    PtAvoidFull i r S g ms b (DY.Libsignal.TripleRatchet.createChain rk pk sk).1 ∧
    PtAvoidFull i r S g ms b (DY.Libsignal.TripleRatchet.createChain rk pk sk).2 := by
  have hprk := ptAvoidFull_hmac hb hrk (ptAvoidFull_dh_of_laws hlaws hb hpk hsk)
  have hinfo : PtAvoidFull i r S g ms b (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") :=
    ptAvoidFull_lit _
  exact ⟨ptAvoidFull_hkdfBlock1 hb hprk hinfo, ptAvoidFull_hkdfBlock2 hb hprk hinfo⟩

theorem ptAvoidFull_chainKeyAt_real (hb : b.length < 32) :
    ∀ (steps : Nat) {ck : DY.Bytes},
      PtAvoidFull i r S g ms b ck →
      PtAvoidFull i r S g ms b (DY.Libsignal.TripleRatchet.chainKeyAt ck steps)
  | 0, _, hck => hck
  | steps + 1, _, hck => ptAvoidFull_chainKeyAt_real hb steps (ptAvoidFull_kdfCk_fst hb hck)

theorem ptAvoidFull_consumeMessageKey_chainKey_real
    {c c' : DY.Libsignal.TripleRatchet.RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hb : b.length < 32)
    (hcons : DY.Libsignal.TripleRatchet.consumeMessageKey c counter = some (seed, c'))
    (hck : PtAvoidFull i r S g ms b c.chainKey) :
    c'.ratchetKey = c.ratchetKey ∧ PtAvoidFull i r S g ms b c'.chainKey := by
  unfold DY.Libsignal.TripleRatchet.consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  injection hcons with hpair; have h2 := congrArg Prod.snd hpair; dsimp only at h2; subst h2
  exact ⟨rfl, ptAvoidFull_kdfCk_fst hb (ptAvoidFull_chainKeyAt_real hb _ hck)⟩

open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (bobRatchetedChain) in
theorem ptAvoidFull_bobFinalSt_real
    {tr : ExecTrace} {p a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : CompSetupSecrecy.BobStartOk tr p a kh regA mh pqIdx spqrMsgIdx)
    (hlaws : ExternCryptoLawsHold i) (hhooks : HooksMatchInterpretation i W)
    (hcompat : Compat i r S g) (hwf : RecordsWF r) (hb32 : b.length < 32)
    (hmr : ModelRun r ms) (hle : tr ≤ runTraceMoves r ms)
    (hbase : ∀ u : DY.Bytes, (runTraceMoves r ms).BaseAttackerKnows u → PtAvoidFull i r S g ms b u)
    (hdhs : PtAvoidFull i r S g ms b (randTerm tr.length 32)) :
    PtAvoidFull i r S g ms b (Comparse.serialize
      (⟨p, bobFinalSt tr a w⟩ :
        DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  have hsec := runPQSecretsGood_of_no_setup hcompat hwf hb32 hmr
  have hpki := runPKIGood_of_no_setup_real hlaws hcompat hwf hb32 hmr.2.1
  have hbase_tr : ∀ u : DY.Bytes, tr.BaseAttackerKnows u → PtAvoidFull i r S g ms b u :=
    fun u hu => hbase u (baseAttackerKnows_le hle hu)
  have hikB : PtAvoidFull i r S g ms b w.ikB := hsec p _ _ (pqxdhStoredAt_mono hle w.hik)
  have hspk : PtAvoidFull i r S g ms b w.spk := hsec p _ _ (pqxdhStoredAt_mono hle w.hspk)
  have hopkG : ∀ o, w.opk = some o → PtAvoidFull i r S g ms b o := by
    intro o ho; have hst := w.hopk; rw [ho] at hst
    rcases hkh : kh.opk with _ | idx <;> rw [hkh] at hst
    · cases hst
    · exact hsec p _ _ (pqxdhStoredAt_mono hle hst)
  have hikA := hpki a w.ikAPk w.vkA w.honest regA
    (CompTrace.eventLoggedAt_mono hle
      ((Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent) _ _ _).symm ▸ w.hreg))
  have hekG := ptAvoidFull_of_attackerKnows_le hle hbase_tr (NetMsgAt.attackerKnows w.hek)
  have hctG := ptAvoidFull_of_attackerKnows_le hle hbase_tr (NetMsgAt.attackerKnows w.hct)
  have hraw_ak : w.raw.AttackerKnows tr := NetMsgAt.attackerKnows w.hmsg
  have hrkG := ptAvoidFull_of_attackerKnows_le hle hbase_tr
    (attackerKnows_ratchetKey_of_parseTrSignalMsg hraw_ak w.hparse)
  have hpqG := ptAvoidFull_of_attackerKnows_le hle hbase_tr
    (attackerKnows_pqRatchet_of_parseTrSignalMsg hraw_ak w.hparse)
  have hpq_run := pqxdhStoredAt_mono hle w.hpq
  have hpqsk : PtAvoidFull i r S g ms b w.pqsk := hsec p _ _ hpq_run
  have hpq_len := kemPk_pqsk_gamma_length hcompat hwf hmr hpq_run
  obtain ⟨hrk0, _, hpqr⟩ := ptAvoidFull_bobAgreement_keys_real hlaws hhooks hb32 hpq_len
    hikB hspk hpqsk hopkG hikA hekG hctG w.hagree
  obtain ⟨hcc1_rk, hcc1_ck⟩ := ptAvoidFull_createChain_real hlaws hb32 hrk0 (ptAvoidFull_x25519Key hrkG) hspk
  have hmyIk := ptAvoidFull_encodeEC (ptAvoidFull_dhPk_of_laws hlaws hb32 hikB)
  have hpeerIk := ptAvoidFull_encodeEC hikA
  have hsid := ptAvoidFull_concat (ptAvoidFull_x25519Key hrkG) hrk0
  have hcc2 := ptAvoidFull_createChain_real hlaws hb32 hcc1_rk (ptAvoidFull_x25519Key hrkG) hdhs
  have hspqr' := ptAvoidFull_spqrRecvState_of w.hspqr
    (ptAvoidFull_spqrInit hpqr (ptAvoidFull_literalToBytes _)) hpqG
  obtain ⟨hc'_rk, hc'_ck⟩ := ptAvoidFull_consumeMessageKey_chainKey_real hb32 w.hcons hcc1_ck
  have hc'_ratchet : PtAvoidFull i r S g ms b w.c'.ratchetKey := by rw [hc'_rk]; exact hrkG
  have hset : DY.Libsignal.TripleRatchet.setRecvChain
      [CompInv.CompPresBob.bobRatchetedChain w.keys w.msg.ratchetKey w.spk] w.c' = [w.c'] := by
    unfold DY.Libsignal.TripleRatchet.setRecvChain; simp [hc'_rk]
  exact ptAvoidFull_serialize_local_tr
    (ls := (⟨p, bobFinalSt tr a w⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState))
    hmyIk hpeerIk hcc2.1 hdhs hcc2.2 hsid hspqr'
    (by
      intro d hd
      change d ∈ DY.Libsignal.TripleRatchet.setRecvChain
        [CompInv.CompPresBob.bobRatchetedChain w.keys w.msg.ratchetKey w.spk] w.c' at hd
      rw [hset, List.mem_singleton] at hd; subst hd; exact ⟨hc'_ratchet, hc'_ck⟩)

end AliceAndSteps

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtAvoid
