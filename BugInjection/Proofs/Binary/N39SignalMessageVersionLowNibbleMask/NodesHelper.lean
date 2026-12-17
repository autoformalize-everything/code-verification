/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import BugInjection.Proofs.Binary.CkptMacro
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real -- proof-setup: allow-public-import
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesMemoCommon
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003B
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Call-3 `+Δ` shift helpers for `N39SignalMessageVersionLowNibbleMask.Nodes`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesHelper

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet
  (TRState computeMac hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte
   parseTrSignalMsg spqrA2B spqrB2A trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics assumedInjective gamma gamma' litOf node ofByteArray
   plaintextTerms prefixTerms principalTerms randTerm spqrKeyBytes storedSecrets storedStates
   trWireBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open DY.Libsignal.Composed.Refinement.Keygen (ExternContractsHoldKeygen keygenLrKyberSeed)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli
  (keygenSetup setup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed0)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (c1PtFast candPrk0 candSalt ck0_23209 cksA0_23209 cksA1_23209 dhsAPub_23209
   dhRatchetA_23209 discontinuityBytes ekAPub_23209 hbSetup ikAPub_23209 ikBPub_23209
   localWhisperMessageKeysBytes mac1_23209 pqr_23209 pqxdhLabelBytes prk0_23209
   rk0_23209 rkA0_23209 rngDhsFast rngEkFast salt1_23209 spkBPub_23209 spqrA2BBytes
   spqrB2ABytes spqrIdx1Bytes whisperRatchetBytes wire1_23209 zeroSaltBytes)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (cert_gClean_lens gClean23209 gamma_gClean23209_enc1 gamma_gClean23209_o1
   gamma_gClean23209_pks gamma_gClean23209_rands gamma_kemEncap_snd_row0 isVer4Wire_trWireMsg
   plaintextTerms_visClean5 sendTerms_visClean5 storedSecrets_t9Clean storedStates_t9Clean
   t8Clean t9Clean visClean5)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (body3Fast_n39 ct3Fast_n39 dhsBFast_23209 mac3Fast_n39 msgMut3_23209 pq3Fast_n39
   rngMsg39_eq_dhsBFast tMut3_23209 wMut3_23209 wire3Fast_n39)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_kemPk gamma'_litOf
   gamma'_randTerm_nz gamma'_trWireMsg gamma_agree_dhPk_real gamma_concat
   gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz hkdfBlock1Fast hkdfBlock2Fast
   hkdfBlock3Fast hmacSha256Fast x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003 (t6Clean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003 (t7Clean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq encMsg1Pure encSig1Pure key0Pure o1Pure pqMsg1Pure
   stA0Pure stA0Pure_rk_comm stA1Pure stB0'Pure stB00Pure stB1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (pqSecrets7003)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (at?_append_other_eq encTrCl)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B (bobTr0)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (view_pack_none x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt bobSt0 encSig encSt ratchetState)
open BugInjection.Proofs.Binary.NodesCommon (hasInfix hasInfix_of_isInfix)
open BugInjection.Proofs.Binary.NodesMemoCommon
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (bridgeSem patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe (MacLenOk macLenOk_litOf)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesKg shiftPqxdhSerNameBytes shiftUtf8HwBytes
   ofByteArray_toUTF8_eq_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_trWire shiftTermOk_trWireMsg)

/-! ## 1. `t9Clean` Post-Setup `PQXDHState` Absence & `tMut3_23209` Properties -/

theorem no_pqxdh_post_t9Clean (cl₁ : Nat) :
    ∀ i, 22 ≤ i → (t9Clean cl₁).getLocalStateAt PQXDHState i = none := by
  intro i hi; unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((t9Clean cl₁).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none by rw [h]; rfl
  unfold t9Clean t8Clean t7Clean bobTr0 t6Clean encTrCl t5
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length t4 (by rw [t4_length]; omega)

theorem parseTrSignalMsg_tMut3_23209 :
    parseTrSignalMsg tMut3_23209 = some msgMut3_23209 := by
  have hm : (litOf mac3Fast_n39).length = DY.Trunc.trunc8Length := by
    rw [show litOf mac3Fast_n39 =
          DY.Literal.literalToBytes ⟨(mac3Fast_n39.map UInt8.ofBitVec).toArray⟩ from rfl,
        DY.Literal.length_literalToBytes]; decide +kernel
  have hl : (DY.Concat.concat wMut3_23209 (litOf mac3Fast_n39)).length -
      DY.Trunc.trunc8Length = wMut3_23209.length := by simp [DY.Concat.length_concat, hm]
  unfold tMut3_23209 parseTrSignalMsg; simp only [hl, DY.Concat.split_concat]
  unfold wMut3_23209; simp only [bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]; rfl

theorem macLenOk_msgMut3_23209 : MacLenOk msgMut3_23209.mac := macLenOk_litOf mac3Fast_n39

/-! ## 2. Combined `ShiftBothOk` for `tMut3_23209` and `t9Clean 64` Prefix Terms -/

def n39DhKeys : List DY.Bytes :=
  [tRnd 0 32, tRnd 5 32, tRnd 10 32, tRnd 22 32, tRnd 24 32, tRnd 38 32]

private theorem stB1_field_eqs :
    (stB1Pure 64).rk =
      hkdfBlock1 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
        (lit "WhisperRatchet") ∧
    (stB1Pure 64).cks =
      hkdfBlock2 (hmac stA0Pure.rk (DY.X25519.agree (dhPk (tRnd 24 32)) (tRnd 38 32)))
        (lit "WhisperRatchet") ∧
    (stB1Pure 64).sid = stA0Pure.sid :=
  ⟨by dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl,
   by dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0]; rw [stA0Pure_rk_comm]; rfl,
   by dsimp only [stB1Pure, stB0'Pure, ratchetState, stB00Pure, bobSt0, stA0Pure, aliceSt, encSig]
      rw [x25519Key_dhPk_eq]⟩

private theorem n39_bothOk_all :
    let P : DY.Bytes → Prop := (· ∈ n39DhKeys)
    ShiftBothOk P tMut3_23209 ∧
    (∀ u ∈ [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], ShiftBothOk P u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩, ⟨"bob", stB1Pure 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftBothOk P r) ∧
    ShiftBothOk P (tRnd 31 32) := by
  let P : DY.Bytes → Prop := (· ∈ n39DhKeys)
  have hIn : ∀ ts, ts ∈ [0, 5, 10, 22, 24, 38] → P (tRnd ts 32) := fun ts h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [P, n39DhKeys]
  have hR : ∀ ts, ShiftBothOk P (tRnd ts 32) := fun _ => shiftBothOk_rand (fun h => by cases h.2)
  have hAgr : ∀ a b, a ∈ [0, 5, 10, 22, 24, 38] → b ∈ [0, 5, 10, 22, 24, 38] →
      ShiftBothOk P (DY.X25519.agree (dhPk (tRnd a 32)) (tRnd b 32)) :=
    fun a b ha hb => shiftBothOk_agree_rand (hR a) (hR b) (hIn a ha) (hIn b hb)
  have hpk10 := shiftBothOk_dhPk (hR 10); have hpk24 := shiftBothOk_dhPk (hR 24)
  have hserA : ShiftBothOk P stA0Pure.myIk := shiftBothOk_serializedIk (shiftBothOk_dhPk (hR 0))
  have hserB : ShiftBothOk P stA0Pure.peerIk := shiftBothOk_serializedIk (shiftBothOk_dhPk (hR 5))
  have hkem := shiftBothOk_kemEncap (P := P) shiftBothOk_kemPk_16 (hR 23)
  have hkeys := shiftBothOk_pqxdhKdf (shiftBothOk_pqxdhIkm (d4 := none)
    (hAgr 10 0 (by decide) (by decide)) (hAgr 5 22 (by decide) (by decide))
    (hAgr 10 22 (by decide) (by decide)) (fun _ h => by cases h) hkem.2)
  have hchA0 := shiftBothOk_createChain_rand hkeys.1 (hR 10) (hR 24) (hIn 10 (by decide)) (hIn 24 (by decide))
  have hstA0_sid : ShiftBothOk P stA0Pure.sid := shiftBothOk_concat hpk24 hkeys.1
  have hstA0_spqr : ShiftBothOk P stA0Pure.spqr := shiftBothOk_spqrInit hkeys.2.2 (shiftBothOk_lit _)
  have hkey0 : ShiftBothOk P key0Pure :=
    shiftBothOk_spqrChainKey hkeys.2.2 (shiftBothOk_lit _) (shiftBothOk_lit _)
  have hspqrS := shiftBothOk_spqrSend hstA0_spqr (shiftBothOk_rand_ge18 (ts := 32) (sz := 64) (by decide))
  have hkck := shiftBothOk_kdfCk hchA0.2
  have hmk1 := shiftBothOk_trMsgKeys hkey0 hkck.2
  have hwire1 := shiftBothOk_trHonestWireMsg 0 0 hpk24
    (shiftBothOk_sym hmk1.1 hmk1.2.2 (hR 31)) hspqrS.2.2
  have henc1 : ShiftBothOk P (encMsg1Pure 64) :=
    shiftBothOk_concat hwire1 (shiftBothOk_computeMac hmk1.2.1 hserA hserB hwire1)
  have hstBPrk := shiftBothOk_hmac hchA0.1 (hAgr 24 38 (by decide) (by decide))
  have hstB1_rk : ShiftBothOk P (stB1Pure 64).rk :=
    stB1_field_eqs.1 ▸ shiftBothOk_hmac hstBPrk
      (shiftBothOk_concat (shiftBothOk_lit _) (shiftBothOk_litByte 1))
  have hstB1_cks : ShiftBothOk P (stB1Pure 64).cks :=
    stB1_field_eqs.2.1 ▸ shiftBothOk_hmac hstBPrk
      (shiftBothOk_concat (shiftBothOk_hmac hstBPrk
        (shiftBothOk_concat (shiftBothOk_lit _) (shiftBothOk_litByte 1)))
        (shiftBothOk_concat (shiftBothOk_lit _) (shiftBothOk_litByte 2)))
  have hspqrB1 : ShiftBothOk P (stB1Pure 64).spqr :=
    shiftBothOk_spqrRecvSt (shiftBothOk_spqrInit hkeys.2.2 (shiftBothOk_lit _)) hspqrS.2.2
  have hmutW : ShiftBothOk P wMut3_23209 :=
    ⟨shiftTermOk_trWireMsg 0 1 0 _ hpk24.1 (shiftBothOk_litOf (P := P) _).1
       (shiftBothOk_litOf (P := P) _).1,
     (dhFlipKeysOk_trWire (x := ⟨0, dhPk (tRnd 24 32), 1, 0, litOf ct3Fast_n39, litOf pq3Fast_n39,
       DY.TrWire.canonicalVariation⟩)).mpr
       ⟨hpk24.2, (shiftBothOk_litOf (P := P) _).2, (shiftBothOk_litOf (P := P) _).2⟩⟩
  refine ⟨shiftBothOk_concat hmutW (shiftBothOk_litOf _), fun u hu => ?_, fun ls hls => ?_, hR 31⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl; exacts [shiftBothOk_dhPk (hR 22), hkem.1, henc1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · exact shiftBothOk_trStateProxyRoots _ hserA hserB hchA0.1 (hR 24) hchA0.2 hstA0_sid hstA0_spqr
        fun _ hc => by dsimp only [stA0Pure, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc; exact ⟨hpk10, hkeys.2.1⟩
    · exact shiftBothOk_trStateProxyRoots _ hserA hserB hchA0.1 (hR 24) hkck.1 hstA0_sid hspqrS.1
        fun _ hc => by dsimp only [stA1Pure, encSt, stA0Pure, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc; exact ⟨hpk10, hkeys.2.1⟩
    · exact shiftBothOk_trStateProxyRoots _ hserB hserA hstB1_rk (hR 38) hstB1_cks
        (stB1_field_eqs.2.2 ▸ hstA0_sid) hspqrB1 fun _ hc => by
          dsimp only [stB1Pure] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpk24, cB'Pure_chainKey_eq 64 ▸ hkck.1⟩

theorem n39_shiftTermOk_all :
    ShiftTermOk tMut3_23209 ∧
    (∀ u ∈ [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], ShiftTermOk u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩, ⟨"bob", stB1Pure 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) ∧
    ShiftTermOk (tRnd 31 32) :=
  let h := n39_bothOk_all
  ⟨h.1.1, fun u hu => (h.2.1 u hu).1, fun ls hls r hr => (h.2.2.1 ls hls r hr).1, h.2.2.2.1⟩

theorem n39_dhFlipKeysOk_all :
    DhFlipKeysOk (· ∈ n39DhKeys) tMut3_23209 ∧
    (∀ u ∈ [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], DhFlipKeysOk (· ∈ n39DhKeys) u) ∧
    (∀ ls ∈ ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩, ⟨"bob", stB1Pure 64⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ n39DhKeys) r) ∧
    DhFlipKeysOk (· ∈ n39DhKeys) (tRnd 31 32) :=
  let h := n39_bothOk_all
  ⟨h.1.2, fun u hu => (h.2.1 u hu).2, fun ls hls r hr => (h.2.2.1 ls hls r hr).2, h.2.2.2.2⟩

/-! ## 3. Pre-Evaluated Concrete Literals & Kernel Disjointness Certificates -/

private def lit_ikAPk : HwBytes := fast_hex_chunks ["5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c"]
private def lit_ikBPk : HwBytes := fast_hex_chunks ["f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62"]
private def lit_spkBPk : HwBytes := fast_hex_chunks ["b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe31418"]
private def lit_ekPk : HwBytes := fast_hex_chunks ["abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d"]
private def lit_dhsAPk : HwBytes := fast_hex_chunks ["5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f"]
private def lit_dhsBPk : HwBytes := fast_hex_chunks ["2a06700acef3b864aeadbdeff8bcfa01d3003bec4a86abcfee1b6fdbcfb9f10d"]
private def lit_dh1 : HwBytes := fast_hex_chunks ["3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b"]
private def lit_dh2 : HwBytes := fast_hex_chunks ["f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554"]
private def lit_dh3 : HwBytes := fast_hex_chunks ["e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776b"]
private def lit_dhInit : HwBytes := fast_hex_chunks ["bf24d4245a79b5b3edee5a05c0db9dd2bcc03bef77d407a7ca38a5597d176308"]
private def lit_dhBob : HwBytes := fast_hex_chunks ["66c79f88b6622a6b4a83e9063fa8a3141961f892ac6c28d6dc01328b428fdc1e"]
private def lit_pqPrk : HwBytes := fast_hex_chunks ["df22c6d90579e0b6f64356e92e9b97e615f4c77c2db228a08086b084735919ec"]
private def lit_keysRk : HwBytes := fast_hex_chunks ["c9867e503508b4317faa250aa37c459e313e499c98c85d1d2318627c4c11ee61"]
private def lit_keysCk : HwBytes := fast_hex_chunks ["afe3ec712c7be76332a6ee0e121f627de6b02413755fbb4eb658890286734de4"]
private def lit_keysPqr : HwBytes := fast_hex_chunks ["11fbe377121d346ca0aa42921730668ad439dab3714f4cddf20e3fcbd7c7b14d"]
private def lit_stA0Prk : HwBytes := fast_hex_chunks ["6a39c68352a485dbfb9541f7981809ba81e505b1de78c7db829c799613542924"]
private def lit_stA0Rk : HwBytes := fast_hex_chunks ["caae2ddc4d9aaf42a3cdf07bab027081abd97ad6d5eafc0e9583d65b489b1e18"]
private def lit_stA0Cks : HwBytes := fast_hex_chunks ["9520ca1ed0f4bb300d42c4c4a0bf81322191cb060985aa1e598d52a73b06b7dc"]
private def lit_salt1 : HwBytes := fast_hex_chunks ["b5399b213211f1887f0fc58535e076775aaff1299a418283e187a9a71ac6a7dc"]
private def lit_seed1 : HwBytes := fast_hex_chunks ["647cea47b1c88e32f2318fb54476be410a8706b28f5bd283c56a3ead784f068f"]
private def lit_stA1Cks : HwBytes := fast_hex_chunks ["83c22513f90874f63c938adb838fb9c1b94d83bdf5090dda0c683d2c241f6e2a"]
private def lit_stBPrk : HwBytes := fast_hex_chunks ["de7f64c00a2012b245ee1f512d25168a65365edbd8c548acc9baa9311d97b462"]
private def lit_rkB1 : HwBytes := fast_hex_chunks ["5e9590021ee499ad8dad40d18fc249677828dc7ea38c4ced48356fdabb2f5ea8"]
private def lit_cksB1 : HwBytes := fast_hex_chunks ["7a945503945368ee0d194e280148045e1e8f456d476f13fe33e21c90da885423"]
private def lit_tg40_prk : HwBytes := fast_hex_chunks ["ec28fc9669c7c6802346d9bdd33f6fcf16817b4f3bccb85fb9834ec145287bfd"]
private def lit_tg40_ck : HwBytes := fast_hex_chunks ["51aaae6665a2fd428bd89dc92b29916b03ad4f38199fab5a1691ad1f93d85c67"]
private def lit_tg40_mk : HwBytes := fast_hex_chunks ["1403bc82778fd9489def4369b2b2a42e1ebab71399687b024763c897eb8606fa"]
private def lit_tg40_iv : HwBytes := fast_hex_chunks ["26c36f73891a0a3f76eedbcb357acab7cc068a029ba94ca63b29bf0d6567b87a"]
private def lit_tg40_fmac : HwBytes := fast_hex_chunks ["e92926fbc7cfaa3908dab8c124fc8f6edcc5d9bbf8d1aa9003979973c3281970"]
private def lit_wire1 : HwBytes := fast_hex_chunks [
  "440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210",
  "fca4e87c39d39d1f29f41085ec2a6c7c2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf9",
  "8b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0f",
  "a1b2c3d4e5f601"
]

private theorem cert_lits_dh :
    ((ikAPub_23209 == lit_ikAPk) && (ikBPub_23209 == lit_ikBPk) &&
     (spkBPub_23209 == lit_spkBPk) && (ekAPub_23209 == lit_ekPk) &&
     (dhsAPub_23209 == lit_dhsAPk) && (x25519PubBytesFast dhsBFast_23209 == lit_dhsBPk) &&
     (x25519DhBytesFast hbSetup.aliceId lit_spkBPk == lit_dh1) &&
     (x25519DhBytesFast rngEkFast lit_ikBPk == lit_dh2) &&
     (x25519DhBytesFast rngEkFast lit_spkBPk == lit_dh3) &&
     (x25519DhBytesFast rngDhsFast lit_spkBPk == lit_dhInit) &&
     (x25519DhBytesFast dhsBFast_23209 lit_dhsAPk == lit_dhBob)) = true := by rfl_kernel

private theorem cert_lits_kdf1 :
    ((hmacSha256Fast zeroSaltBytes
        (discontinuityBytes ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ compKyberSs0)))) == lit_pqPrk) &&
     (hmacSha256Fast lit_pqPrk (pqxdhLabelBytes ++ [0x01#8]) == lit_keysRk) &&
     (hmacSha256Fast lit_pqPrk (lit_keysRk ++ (pqxdhLabelBytes ++ [0x02#8])) == lit_keysCk) &&
     (hmacSha256Fast lit_pqPrk (lit_keysCk ++ (pqxdhLabelBytes ++ [0x03#8])) == lit_keysPqr) &&
     (hmacSha256Fast lit_keysRk lit_dhInit == lit_stA0Prk) &&
     (hmacSha256Fast lit_stA0Prk (whisperRatchetBytes ++ [0x01#8]) == lit_stA0Rk) &&
     (hmacSha256Fast lit_stA0Prk (lit_stA0Rk ++ (whisperRatchetBytes ++ [0x02#8])) == lit_stA0Cks) &&
     (hmacSha256Fast lit_stA0Cks [0x01#8] == lit_seed1) &&
     (hmacSha256Fast lit_stA0Cks [0x02#8] == lit_stA1Cks) &&
     (spqrKeyBytes (spqrChainKeyFast lit_keysPqr spqrA2BBytes spqrIdx1Bytes) == lit_salt1)) = true := by
  rfl_kernel

private theorem cert_lits_kdf2 :
    ((hmacSha256Fast lit_salt1 lit_seed1 == lit_tg40_prk) &&
     (hmacSha256Fast lit_tg40_prk (localWhisperMessageKeysBytes ++ [0x01#8]) == lit_tg40_ck) &&
     (hmacSha256Fast lit_tg40_prk (lit_tg40_ck ++ (localWhisperMessageKeysBytes ++ [0x02#8])) == lit_tg40_mk) &&
     (hmacSha256Fast lit_tg40_prk (lit_tg40_mk ++ (localWhisperMessageKeysBytes ++ [0x03#8])) == lit_tg40_iv) &&
     (wire1_23209 == lit_wire1) &&
     (hmacSha256Fast lit_tg40_mk ((0x05#8 :: lit_ikAPk) ++ ((0x05#8 :: lit_ikBPk) ++ lit_wire1)) == lit_tg40_fmac) &&
     (hmacSha256Fast lit_stA0Rk lit_dhBob == lit_stBPrk) &&
     (hmacSha256Fast lit_stBPrk (whisperRatchetBytes ++ [0x01#8]) == lit_rkB1) &&
     (hmacSha256Fast lit_stBPrk (lit_rkB1 ++ (whisperRatchetBytes ++ [0x02#8])) == lit_cksB1) &&
     (trWireBytes [] DY.TrWire.canonicalVariation
       { version := 0, ratchetKey := lit_dhsAPk, counter := 1, previousCounter := 0,
         ciphertext := ct3Fast_n39 } pq3Fast_n39 == wire3Fast_n39) &&
     (wire3Fast_n39 ++ mac3Fast_n39 == body3Fast_n39)) = true := by rfl_kernel

private def pk39Bytes : List HwBytes :=
  [lit_ikAPk, lit_ikBPk, lit_spkBPk, lit_ekPk, lit_dhsAPk, lit_dhsBPk]

private def concrete39Lit : List HwBytes :=
  [hbSetup.aliceId, hbSetup.bobId, hbSetup.spk, fillFresh 16 64,
   rngEkFast, compKyberE0, rngDhsFast, mlkemSeed0, dhsBFast_23209,
   discontinuityBytes, compKyberSs0,
   lit_dh1, lit_dh2, lit_dh3, lit_dhInit, lit_dhBob,
   lit_dh3 ++ compKyberSs0, lit_dhsAPk ++ lit_keysRk,
   lit_pqPrk, lit_keysRk, lit_keysCk, lit_keysPqr,
   lit_stA0Prk, lit_stA0Rk, lit_stA0Cks, lit_salt1, lit_seed1, lit_stA1Cks,
   lit_tg40_prk, lit_tg40_ck, lit_tg40_mk, lit_tg40_iv, lit_tg40_fmac,
   lit_stBPrk, lit_rkB1, lit_cksB1]

private def len32Lits : List HwBytes :=
  [lit_ikAPk, lit_ikBPk, lit_spkBPk, lit_ekPk, lit_dhsAPk, lit_dhsBPk,
   lit_dh1, lit_dh2, lit_dh3, lit_dhInit, lit_dhBob, lit_pqPrk,
   lit_keysRk, lit_keysCk, lit_keysPqr, lit_stA0Prk, lit_stA0Rk,
   lit_stA0Cks, lit_salt1, lit_seed1, lit_stA1Cks, lit_tg40_prk,
   lit_tg40_ck, lit_tg40_mk, lit_tg40_iv, lit_tg40_fmac, compKyberSs0,
   discontinuityBytes, dhsBFast_23209, lit_rkB1]

private def anchor39Keys : List HwBytes :=
  [lit_keysCk, lit_stA1Cks, hbSetup.aliceId, hbSetup.bobId, hbSetup.spk, fillFresh 16 64]

private def inj39Bytes : List HwBytes := pk39Bytes ++ [rngDhsFast]

private theorem not_isSuffix_of_not_hasInfix {a b c : HwBytes}
    (h : (!hasInfix a c) = true) : ¬ List.IsSuffix (a ++ b) c := by
  rintro ⟨pre, hpre⟩
  rw [hasInfix_of_isInfix ⟨pre, b, by simpa [List.append_assoc] using hpre⟩] at h; cases h

private def checkExtra39Bool (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  (extraLeaves.all fun e =>
    ((e.2.2.length == 32) || (e.2.2.length == 64)) && (e.2.2.any fun b => decide (128 ≤ b.toNat))) &&
  (extraLeaves.all fun e => (pk39Bytes ++ concrete39Lit).all fun b => e.2.2 != b) &&
  (extraLeaves.all fun e => anchor39Keys.all fun a => !hasInfix a e.2.2) &&
  (extraLeaves.all fun e₁ => extraLeaves.all fun e₂ =>
    (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
      (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
         (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  (extraLeaves.all fun e => (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  (inj39Bytes.all fun b =>
    (extraLeaves.all fun e =>
      !(decide (e.2.2.length ≤ b.length) && (b.drop (b.length - e.2.2.length) == e.2.2))) &&
    (anchor39Keys.all fun a => !hasInfix a b) &&
    (b.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => b != lb))

private theorem cert_extra39 : checkExtra39Bool (shiftExtraLeavesKg keygenSetup false) = true := by
  have h : (forceListBV8 keygenSetup.coinsA fun cA =>
      forceListBV8 keygenSetup.coinsB fun cB =>
        checkExtra39Bool (shiftExtraLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)) = true := by rfl_kernel
  rwa [forceListBV8_eq, forceListBV8_eq] at h

private def asciiLits : List HwBytes :=
  [shiftUtf8HwBytes "alice", shiftUtf8HwBytes "bob",
   shiftUtf8HwBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024",
   shiftUtf8HwBytes "WhisperRatchet", shiftUtf8HwBytes "WhisperMessageKeys",
   pqxdhLabelBytes, whisperRatchetBytes, localWhisperMessageKeysBytes,
   zeroSaltBytes, spqrA2BBytes, spqrB2ABytes, spqrIdx1Bytes]

private theorem cert_pk39_ascii_lens :
    ((pk39Bytes.all fun p =>
       (p.length == 32) && (p.any fun c => decide (128 ≤ c.toNat)) &&
       (concrete39Lit.all fun b => b != p)) &&
     (asciiLits.all fun s => s.all fun c => decide (c.toNat < 128)) &&
     (len32Lits.all fun b => b.length == 32) &&
     (lit_wire1.length == 135) && ((aesCbcEncryptFast lit_tg40_ck lit_tg40_iv c1PtFast).length == 16) &&
     (mac1_23209.length == 8) && (compKyberCt0.length == 1568) && (pqxdhLabelBytes.length == 46) &&
     (whisperRatchetBytes.length == 14) && (localWhisperMessageKeysBytes.length == 18) &&
     (c1PtFast.length == 9) && (body3Fast_n39.length == 105) && (wire3Fast_n39.length == 97) &&
     (mac3Fast_n39.length == 8) && (ct3Fast_n39.length == 16) && (pq3Fast_n39.length == 37)) = true := by
  rfl_kernel

/-! ## 4. Structural `MemoDisj39` Helpers -/

private def AllAscii (b : HwBytes) : Prop := ∀ c ∈ b, c.toNat < 128

private def P39 (interp' : ExternInterpretation) (S0 : OpaqueSymbolSemantics) (g0 : Ghost)
    (y : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2) ∧
  (y.2.2 ∉ pk39Bytes ∨
    ∃ s ∈ n39DhKeys, y.2.2 = gamma interp' S0 g0 (dhPk s) ∧
      y.2.1 = (gamma' interp' S0 g0 (dhPk s)).shape)

private abbrev MemoDisj39 (interp' : ExternInterpretation) (S0 : OpaqueSymbolSemantics)
    (g0 : Ghost) (t : DY.Bytes) : Prop :=
  MemoAll (P39 interp' S0 g0) interp' S0 g0 t

private theorem extraLeaves_len_nonAscii :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      (e.2.2.length = 32 ∨ e.2.2.length = 64) ∧ ∃ c ∈ e.2.2, 128 ≤ c.toNat := by
  have h := cert_extra39; unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

private theorem pk39_props :
    ∀ p ∈ pk39Bytes, p.length = 32 ∧ (∃ c ∈ p, 128 ≤ c.toNat) ∧ ∀ b ∈ concrete39Lit, b ≠ p := by
  have h := cert_pk39_ascii_lens
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true, decide_eq_true_eq] at h
  exact fun p hp =>
    ⟨(h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 p hp).1.1, (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 p hp).1.2,
     (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 p hp).2⟩

private theorem p39_of_len {interp' S0 g0 t sh b} (h : b.length ≠ 32 ∧ b.length ≠ 64) :
    P39 interp' S0 g0 (t, sh, b) :=
  ⟨fun e he heq => by rcases (extraLeaves_len_nonAscii e he).1 with h1 | h1 <;> rw [heq] at h1
                      exacts [h.1 h1, h.2 h1],
   Or.inl fun hpk => h.1 (pk39_props b hpk).1⟩

private theorem p39_of_lt32 {interp' S0 g0} (t sh : DY.Bytes) (b : HwBytes) (h : b.length < 32) :
    P39 interp' S0 g0 (t, sh, b) := p39_of_len ⟨by omega, by omega⟩

private theorem p39_of_ascii {interp' S0 g0 t sh b} (ha : AllAscii b) :
    P39 interp' S0 g0 (t, sh, b) :=
  ⟨fun e he heq => by obtain ⟨c, hc, _⟩ := (extraLeaves_len_nonAscii e he).2; rw [heq] at hc; have := ha c hc; omega,
   Or.inl fun hpk => by obtain ⟨c, hc, _⟩ := (pk39_props b hpk).2.1; have := ha c hc; omega⟩

private theorem p39_of_mem {interp' S0 g0 t sh b} (hm : b ∈ concrete39Lit) :
    P39 interp' S0 g0 (t, sh, b) := by
  have h := cert_extra39; unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact ⟨fun e he => h.1.1.1.1.2 e he b (List.mem_append_right _ hm),
    Or.inl fun hpk => (pk39_props b hpk).2.2 b hm rfl⟩

private theorem pkExtraDisj39_of_mem {b : HwBytes} (hm : b ∈ pk39Bytes) :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ b := by
  have h := cert_extra39; unfold checkExtra39Bool at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact fun e he => h.1.1.1.1.2 e he b (List.mem_append_left _ hm)

private theorem ascii39_all : ∀ s ∈ asciiLits, AllAscii s := by
  have h := cert_pk39_ascii_lens
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem len32_39_all : ∀ b ∈ len32Lits, b.length = 32 := by
  have h := cert_pk39_ascii_lens
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem memoDisj39_hmac {interp' S0 g0} (hReal : RealPrimsMatch interp')
    {a b : DY.Bytes} {aB bB outB : HwBytes}
    (ma : MemoDisj39 interp' S0 g0 a) (mb : MemoDisj39 interp' S0 g0 b)
    (ha : gamma interp' S0 g0 a = aB) (hb : gamma interp' S0 g0 b = bB)
    (heq : hmacSha256Fast aB bB = outB) (hm : outB ∈ concrete39Lit := by simp [concrete39Lit]) :
    MemoDisj39 interp' S0 g0 (hmac a b) ∧ gamma interp' S0 g0 (hmac a b) = outB :=
  ⟨memoAll_kdf hReal ma mb (by rw [ha, hb, heq]; exact p39_of_mem hm),
   by rw [gamma_hmac_real S0 g0 hReal, ha, hb, heq]⟩

private theorem p39_info_byte {interp' S0 g0 t sh info infoB} {b : BitVec 8}
    (hinfo : gamma interp' S0 g0 info = infoB) (hAsc : AllAscii infoB) (hb : b.toNat < 128) :
    P39 interp' S0 g0 (t, sh, gamma interp' S0 g0 info ++ [b]) :=
  p39_of_ascii (hinfo.symm ▸ fun _ hc =>
    (List.mem_append.mp hc).elim (hAsc _) (fun h => by rw [List.mem_singleton] at h; subst h; exact hb))

private theorem memoDisj39_hkdf12 {interp' S0 g0} (hReal : RealPrimsMatch interp')
    {prk : DY.Bytes} {prkB b1 b2 : HwBytes} (s : String)
    (mPrk : MemoDisj39 interp' S0 g0 prk) (hprk : gamma interp' S0 g0 prk = prkB)
    (heq1 : hmacSha256Fast prkB (shiftUtf8HwBytes s ++ [0x01#8]) = b1)
    (heq2 : hmacSha256Fast prkB (b1 ++ (shiftUtf8HwBytes s ++ [0x02#8])) = b2)
    (hAscM : shiftUtf8HwBytes s ∈ asciiLits := by simp [asciiLits])
    (hLen1M : b1 ∈ len32Lits := by simp [len32Lits])
    (hLenI : (shiftUtf8HwBytes s).length + 1 ≠ 32 ∧ (shiftUtf8HwBytes s).length + 1 ≠ 0 := by decide)
    (hm1 : b1 ∈ concrete39Lit := by simp [concrete39Lit])
    (hm2 : b2 ∈ concrete39Lit := by simp [concrete39Lit]) :
    (MemoDisj39 interp' S0 g0 (hkdfBlock1 prk (lit s)) ∧ gamma interp' S0 g0 (hkdfBlock1 prk (lit s)) = b1) ∧
    (MemoDisj39 interp' S0 g0 (hkdfBlock2 prk (lit s)) ∧ gamma interp' S0 g0 (hkdfBlock2 prk (lit s)) = b2) := by
  have hAsc := ascii39_all _ hAscM
  have hLen1 := len32_39_all _ hLen1M
  have hinfo : gamma interp' S0 g0 (lit s) = shiftUtf8HwBytes s := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]
  have mInfo : MemoDisj39 interp' S0 g0 (lit s) :=
    memoAll_lit _ (p39_of_ascii (by rw [ofByteArray_toUTF8_eq_shift]; exact hAsc))
  have hg1 : gamma interp' S0 g0 (hkdfBlock1 prk (lit s)) = b1 := by
    unfold hkdfBlock1; rw [gamma_hmac_real S0 g0 hReal, hprk, gamma_concat, hinfo, gamma_litByte_eq]; exact heq1
  have m1 := memoAll_hkdfBlock1 hReal mPrk mInfo (memoAll_lit _ (p39_of_lt32 _ _ _ (by simp [ofByteArray])))
    (fun _ _ => p39_info_byte hinfo hAsc (by decide)) (fun _ _ => by rw [hprk, hinfo, heq1]; exact p39_of_mem hm1)
  have hg2 : gamma interp' S0 g0 (hkdfBlock2 prk (lit s)) = b2 := by
    unfold hkdfBlock2; rw [gamma_hmac_real S0 g0 hReal, hprk, gamma_concat, gamma_concat, hg1, hinfo, gamma_litByte_eq]; exact heq2
  have m2 := memoAll_hkdfBlock2 hReal mPrk m1 mInfo (memoAll_lit _ (p39_of_lt32 _ _ _ (by simp [ofByteArray])))
    (fun _ _ => p39_info_byte hinfo hAsc (by decide))
    (fun _ _ => p39_of_len (by rw [hg1, hinfo]; simp only [List.length_append, List.length_singleton]; omega))
    (fun _ _ => by rw [hprk, hg1, hinfo, heq2]; exact p39_of_mem hm2)
  exact ⟨⟨m1, hg1⟩, ⟨m2, hg2⟩⟩

private theorem memoDisj39_hkdf123 {interp' S0 g0} (hReal : RealPrimsMatch interp')
    {prk : DY.Bytes} {prkB b1 b2 b3 : HwBytes} (s : String)
    (mPrk : MemoDisj39 interp' S0 g0 prk) (hprk : gamma interp' S0 g0 prk = prkB)
    (heq1 : hmacSha256Fast prkB (shiftUtf8HwBytes s ++ [0x01#8]) = b1)
    (heq2 : hmacSha256Fast prkB (b1 ++ (shiftUtf8HwBytes s ++ [0x02#8])) = b2)
    (heq3 : hmacSha256Fast prkB (b2 ++ (shiftUtf8HwBytes s ++ [0x03#8])) = b3)
    (hAscM : shiftUtf8HwBytes s ∈ asciiLits := by simp [asciiLits])
    (hLen1M : b1 ∈ len32Lits := by simp [len32Lits])
    (hLen2M : b2 ∈ len32Lits := by simp [len32Lits])
    (hLenI : (shiftUtf8HwBytes s).length + 1 ≠ 32 ∧ (shiftUtf8HwBytes s).length + 1 ≠ 0 := by decide)
    (hm1 : b1 ∈ concrete39Lit := by simp [concrete39Lit])
    (hm2 : b2 ∈ concrete39Lit := by simp [concrete39Lit])
    (hm3 : b3 ∈ concrete39Lit := by simp [concrete39Lit]) :
    (MemoDisj39 interp' S0 g0 (hkdfBlock1 prk (lit s)) ∧ gamma interp' S0 g0 (hkdfBlock1 prk (lit s)) = b1) ∧
    (MemoDisj39 interp' S0 g0 (hkdfBlock2 prk (lit s)) ∧ gamma interp' S0 g0 (hkdfBlock2 prk (lit s)) = b2) ∧
    (MemoDisj39 interp' S0 g0 (hkdfBlock3 prk (lit s)) ∧ gamma interp' S0 g0 (hkdfBlock3 prk (lit s)) = b3) := by
  have hAsc := ascii39_all _ hAscM
  have hLen2 := len32_39_all _ hLen2M
  have hinfo : gamma interp' S0 g0 (lit s) = shiftUtf8HwBytes s := by
    unfold lit; rw [gamma_literalToBytes_eq, ofByteArray_toUTF8_eq_shift]
  have mInfo : MemoDisj39 interp' S0 g0 (lit s) :=
    memoAll_lit _ (p39_of_ascii (by rw [ofByteArray_toUTF8_eq_shift]; exact hAsc))
  obtain ⟨h1, ⟨m2, hg2⟩⟩ := memoDisj39_hkdf12 hReal s mPrk hprk heq1 heq2 hAscM hLen1M hLenI hm1 hm2
  have hg3 : gamma interp' S0 g0 (hkdfBlock3 prk (lit s)) = b3 := by
    unfold hkdfBlock3; rw [gamma_hmac_real S0 g0 hReal, hprk, gamma_concat, gamma_concat, hg2, hinfo, gamma_litByte_eq]; exact heq3
  exact ⟨h1, ⟨m2, hg2⟩, ⟨memoAll_hkdfBlock3 hReal mPrk m2 mInfo
    (memoAll_lit _ (p39_of_lt32 _ _ _ (by simp [ofByteArray])))
    (fun _ _ => p39_info_byte hinfo hAsc (by decide))
    (fun _ _ => p39_of_len (by rw [hg2, hinfo]; simp only [List.length_append, List.length_singleton]; omega))
    (fun _ _ => by rw [hprk, hg2, hinfo, heq3]; exact p39_of_mem hm3), hg3⟩⟩

private theorem assumedInjective_nonInj :
    (∀ a b : DY.Bytes, assumedInjective (DY.Concat.concat a b) = false) ∧
    (∀ ver rk cnt pcnt ct pq ev,
      assumedInjective (DY.TrWire.trWireMsg ver rk cnt pcnt ct pq ev) = false) ∧
    (∀ bs : HwBytes, assumedInjective (litOf bs) = false) :=
  ⟨fun a b => by
     change assumedInjective ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack = false
     unfold assumedInjective; simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_false],
   fun _ _ _ _ _ _ _ => by
     unfold assumedInjective; dsimp only [DY.TrWire.trWireMsg, DY.TrWire.CanTrWireMsg.trWireMsg, DY.TrWire.instCanTrWireMsgBytes]
     simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self],
   fun bs => by
     change assumedInjective ({ lit := ByteArray.mk (bs.map UInt8.ofBitVec).toArray } : DY.Literal.Literal.SubF DY.Bytes).pack = false
     unfold assumedInjective; simp (disch := decide) only [view_pack_none, Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_false]⟩

private theorem memoDisj39_proxyRoots {interp' S0 g0}
    (hAsc : ∀ s, s = "alice" ∨ s = "bob" → AllAscii (shiftUtf8HwBytes s))
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hp1 : ls.participant = "alice" ∨ ls.participant = "bob")
    (hp2 : ls.state.peer = "alice" ∨ ls.state.peer = "bob")
    (hrc : ∀ c ∈ ls.state.recv, c.rIdx < 20)
    (hcore : ∀ t ∈ [ls.state.myIk, ls.state.peerIk, ls.state.rk, ls.state.dhs, ls.state.cks,
        ls.state.sid, ls.state.spqr] ++ ls.state.recv.flatMap (fun c => [c.ratchetKey, c.chainKey]),
      MemoDisj39 interp' S0 g0 t) :
    ∀ p ∈ trStateProxyRoots ls, MemoDisj39 interp' S0 g0 p := by
  have hStr : ∀ s, s = "alice" ∨ s = "bob" →
      P39 interp' S0 g0 (DY.Literal.literalToBytes s.toUTF8, DY.Literal.literalToBytes s.toUTF8, ofByteArray s.toUTF8) :=
    fun s hs => p39_of_ascii (by rw [ofByteArray_toUTF8_eq_shift]; exact hAsc s hs)
  have hancM : MemoDisj39 interp' S0 g0 (stateAnchorPair ls).1 ∧ MemoDisj39 interp' S0 g0 (stateAnchorPair ls).2 := by
    unfold stateAnchorPair
    cases hgl : ls.state.recv.getLast? with
    | none => exact ⟨hcore _ (by simp), memoAll_lit .empty (p39_of_lt32 _ _ _ (by simp [ofByteArray]))⟩
    | some cLast =>
      have hc := List.mem_of_getLast? hgl
      exact ⟨hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨cLast, hc, by simp⟩)),
        memoAll_recvTailTerm p39_of_lt32 cLast (hrc cLast hc)⟩
  intro p hp; unfold trStateProxyRoots at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact (memoAll_bool_serialize p39_of_lt32 true h).1
  · exact (memoAll_bool_serialize p39_of_lt32 false h).1
  · exact memoAll_slowString_serialize p39_of_lt32 _ (hStr _ hp1) h
  · exact memoAll_slowString_serialize p39_of_lt32 _ (hStr _ hp2) h
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hcore _ (by simp)
  · exact (memoAll_uint32_serialize p39_of_lt32 _ h).1
  · exact (memoAll_uint32_serialize p39_of_lt32 _ h).1
  · subst h; exact hcore _ (by simp)
  · exact (memoAll_slowNat_serialize p39_of_lt32 _ h).1
  · rcases h with rfl | rfl | rfl | rfl
    exacts [hcore _ (by simp), memoAll_lit .empty (p39_of_lt32 _ _ _ (by simp [ofByteArray])), hancM.1, hancM.2]
  · obtain ⟨c, hc, hcm⟩ := h
    rcases hcm with ((rfl | rfl) | h1) | h2
    exacts [hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩)),
      hcore _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩)),
      (memoAll_uint32_serialize p39_of_lt32 _ h1).1, (memoAll_slowNat_serialize p39_of_lt32 _ h2).1]

/-! ## 5. Main `ExtraLeavesDisjoint` & `DhKeysDisjoint` for `t9Clean 64` + `tMut3_23209` -/

theorem extraAndDhDisjoint_n39_clean5
    {interp : ExternInterpretation}
    (_hc : ExternContractsHoldKeygen interp)
    (hReal : RealPrimsMatch
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)))
    (hc0 : ExternContractsHoldCli
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)))
    (hSpqr : RealSpqrSemantics (bridgeSem interp keygenSetup))
    (hkpk : (bridgeSem interp keygenSetup).kemPk (fillFresh 16 64) = compKyberPk)
    (ha : (compRecordsReal
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup).alice = "alice")
    (hb : (compRecordsReal
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup).bob = "bob")
    (hopk : (compRecordsReal
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup).withOpk = false) :
    let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
    let r0 := compRecordsReal interp' setup
    let S0 := bridgeSem interp keygenSetup
    ExtraLeavesDisjoint interp' r0 S0 gClean23209 (t9Clean 64) (visClean5 64)
      [tMut3_23209] (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r0 S0 gClean23209 (t9Clean 64) (visClean5 64)
      [tMut3_23209] (shiftExtraLeavesKg keygenSetup false) n39DhKeys := by
  set interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  set r0 := compRecordsReal interp' setup; set S0 := bridgeSem interp keygenSetup
  let M := MemoDisj39 interp' S0 gClean23209
  have hEq1 := cert_lits_dh; simp only [Bool.and_eq_true, beq_iff_eq] at hEq1
  rcases hEq1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eq_ikAPk, eq_ikBPk⟩, eq_spkBPk⟩, eq_ekPk⟩, eq_dhsAPk⟩,
    eq_dhsBPk⟩, eq_dh1⟩, eq_dh2⟩, eq_dh3⟩, eq_dhInit⟩, eq_dhBob⟩
  have hEq2 := cert_lits_kdf1; simp only [Bool.and_eq_true, beq_iff_eq] at hEq2
  rcases hEq2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨eq_pqPrk, eq_keysRk⟩, eq_keysCk⟩, eq_keysPqr⟩, eq_stA0Prk⟩,
    eq_stA0Rk⟩, eq_stA0Cks⟩, eq_seed1⟩, eq_stA1Cks⟩, eq_salt1_raw⟩
  have hEq3 := cert_lits_kdf2; simp only [Bool.and_eq_true, beq_iff_eq] at hEq3
  rcases hEq3 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eq_tg40_prk, eq_tg40_ck⟩, eq_tg40_mk⟩, eq_tg40_iv⟩, eq_wire1⟩,
    eq_tg40_fmac⟩, eq_stBPrk⟩, eq_rkB1⟩, eq_cksB1⟩, eq_wire3⟩, eq_body3⟩
  have hAL := cert_pk39_ascii_lens
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hAL
  rcases hAL with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hAsc⟩, h32⟩, hl_wire1⟩, hl_ct0⟩, hl_mac1⟩,
    hl_kyberCt0⟩, _⟩, _⟩, _⟩, hl_c1Pt⟩, hl_body3⟩, hl_wire3⟩, hl_mac3⟩, hl_ct3⟩, hl_pq3⟩
  have hl := cert_gClean_lens; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨⟨hl0, hl5⟩, hl10⟩, hl22⟩, hl23⟩, hl24⟩, hl32⟩, hl38⟩
  obtain ⟨hr0, hr5, hr10, hr16, hr22, hr23, hr24, hr31, hr32, hr38⟩ := gamma_gClean23209_rands interp' S0
  obtain ⟨hpk0, hpk5, hpk10, hpk22, hpk24, _⟩ := gamma_gClean23209_pks S0 hReal
  obtain ⟨hct0, hrk0, hck0, hpqr0⟩ := gamma_gClean23209_o1 hc0 hReal hkpk
  obtain ⟨hkey0, _, _, _, hstA0_rk, hstA0_cks, hstA1_cks, _, hwire1, hmac1, _⟩ :=
    gamma_gClean23209_enc1 hc0 hReal hSpqr hkpk
  have hcert := cert_extra39; unfold checkExtra39Bool at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨_, _⟩, hExAnc⟩, hExPair⟩, hExLit⟩, hInjEx⟩ := hcert
  have eq_prk0 : prk0_23209 = lit_pqPrk := by
    unfold prk0_23209 candPrk0; dsimp only
    rw [show x25519PubBytesFast hbSetup.bobId = ikBPub_23209 from rfl,
      show x25519PubBytesFast hbSetup.spk = spkBPub_23209 from rfl,
      eq_ikBPk, eq_spkBPk, eq_dh1, eq_dh2, eq_dh3, eq_pqPrk]
  have eq_rk0 : rk0_23209 = lit_keysRk := by
    unfold rk0_23209 hkdfBlock1Fast; simp only [eq_prk0, eq_keysRk]
  have eq_ck0 : ck0_23209 = lit_keysCk := by
    unfold ck0_23209 hkdfBlock2Fast hkdfBlock1Fast
    simp only [forceListBV8_eq, eq_prk0, eq_keysRk, eq_keysCk]
  have eq_pqr0 : pqr_23209 = lit_keysPqr := by
    unfold pqr_23209 hkdfBlock3Fast hkdfBlock2Fast hkdfBlock1Fast
    simp only [forceListBV8_eq, eq_prk0, eq_keysRk, eq_keysCk, eq_keysPqr]
  have eq_salt1 : salt1_23209 = lit_salt1 := by
    unfold salt1_23209 candSalt
    change spqrKeyBytes (spqrChainKeyFast pqr_23209 spqrA2BBytes spqrIdx1Bytes) = _
    rw [eq_pqr0, eq_salt1_raw]
  have eq_rkA0 : rkA0_23209 = lit_stA0Rk := by
    unfold rkA0_23209 dhRatchetA_23209 hkdfBlock1Fast
    simp only [eq_rk0, eq_spkBPk, eq_dhInit, eq_stA0Prk, eq_stA0Rk]
  have eq_cksA0 : cksA0_23209 = lit_stA0Cks := by
    unfold cksA0_23209 dhRatchetA_23209 hkdfBlock2Fast hkdfBlock1Fast
    simp only [forceListBV8_eq, eq_rk0, eq_spkBPk, eq_dhInit, eq_stA0Prk, eq_stA0Rk, eq_stA0Cks]
  have eq_cksA1 : cksA1_23209 = lit_stA1Cks := by
    unfold cksA1_23209; rw [eq_cksA0, eq_stA1Cks]
  have mLb : ∀ b : UInt8, M (litByte b) := fun _ =>
    memoAll_lit _ (p39_of_lt32 _ _ _ (by simp [ofByteArray]))
  have h38_fast : gamma interp' S0 gClean23209 (tRnd 38 32) = dhsBFast_23209 :=
    hr38.trans rngMsg39_eq_dhsBFast
  have mRandMem : ∀ {ts sz b}, sz ≠ 0 → gamma interp' S0 gClean23209 (tRnd ts sz) = b →
      b ∈ concrete39Lit → M (tRnd ts sz) :=
    fun hnz hg hm => memoAll_rand hnz (by
      rw [← gamma_randTerm_nz interp' S0 gClean23209 hnz]
      change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 (tRnd _ _))
      rw [hg]; exact p39_of_mem hm)
  have m0 := mRandMem (by decide) hr0 (by simp [concrete39Lit])
  have m5 := mRandMem (by decide) hr5 (by simp [concrete39Lit])
  have m10 := mRandMem (by decide) hr10 (by simp [concrete39Lit])
  have m16 := mRandMem (by decide) hr16 (by simp [concrete39Lit])
  have m22 := mRandMem (by decide) hr22 (by simp [concrete39Lit])
  have m23 := mRandMem (by decide) hr23 (by simp [concrete39Lit])
  have m24 := mRandMem (by decide) hr24 (by simp [concrete39Lit])
  have m31 : M (tRnd 31 32) := memoAll_rand (by decide) (by
    rw [← gamma_randTerm_nz interp' S0 gClean23209 (by decide)]
    change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 (tRnd 31 32))
    rw [hr31]; exact p39_of_len ⟨by omega, by omega⟩)
  have m32 := mRandMem (by decide) hr32 (by simp [concrete39Lit])
  have m38 := mRandMem (by decide) h38_fast (by simp [concrete39Lit])
  have mPkOf : ∀ {sk} {skB pkB : HwBytes}, sk ∈ n39DhKeys →
      gamma interp' S0 gClean23209 sk = skB → skB.length = 32 → M sk →
      x25519PubBytesFast skB = pkB → pkB ∈ pk39Bytes → M (dhPk sk) :=
    fun {sk} {skB} {pkB} hmem hgam hlen msk hpk hpkm => by
      have hlen' : (gamma interp' S0 gClean23209 sk).length = 32 := by rw [hgam]; exact hlen
      have hpk' : x25519PubBytesFast (gamma interp' S0 gClean23209 sk) = pkB := by rw [hgam]; exact hpk
      exact memoAll_dhPk hReal hlen' msk ⟨hpk'.symm ▸ pkExtraDisj39_of_mem hpkm,
        Or.inr ⟨_, hmem, (gamma_dhPk_real S0 gClean23209 hReal hlen').symm,
          by rw [gamma'_dhPk_real S0 gClean23209 hReal hlen']; rfl⟩⟩
  have mPk0 := mPkOf (by simp [n39DhKeys]) hr0 hl0 m0 eq_ikAPk (by simp [pk39Bytes])
  have mPk5 := mPkOf (by simp [n39DhKeys]) hr5 hl5 m5 eq_ikBPk (by simp [pk39Bytes])
  have mPk10 := mPkOf (by simp [n39DhKeys]) hr10 hl10 m10 eq_spkBPk (by simp [pk39Bytes])
  have mPk22 : M o1Pure.ek := mPkOf (by simp [n39DhKeys]) hr22 hl22 m22 eq_ekPk (by simp [pk39Bytes])
  have mPk24 := mPkOf (by simp [n39DhKeys]) hr24 hl24 m24 eq_dhsAPk (by simp [pk39Bytes])
  have mPk38 := mPkOf (by simp [n39DhKeys]) h38_fast (by rw [← h38_fast, hr38]; exact hl38) m38
    eq_dhsBPk (by simp [pk39Bytes])
  have hpk16 : gamma interp' S0 gClean23209 (DY.PQKem.kemPk (tRnd 16 64)) = compKyberPk := by
    unfold gamma; rw [gamma'_kemPk]
    change S0.kemPk (gamma interp' S0 gClean23209 (tRnd 16 64)) = _; rw [hr16, hkpk]
  have hlen23 : (gamma interp' S0 gClean23209 (tRnd 23 32)).length = 32 := by rw [hr23]; exact hl23
  have mCt0 : M o1Pure.ct :=
    memoAll_kemEncap_fst hlen23 (memoAll_kemPk m16) m23 hct0 (fun _ _ => p39_of_len ⟨by omega, by omega⟩)
  have hss0_g := gamma_kemEncap_snd_row0 S0 gClean23209 hReal hpk16 hr23
  have mSs0 := memoAll_kemEncap_snd hlen23 (memoAll_kemPk m16) m23 hss0_g
    (fun _ _ => p39_of_mem (by simp [concrete39Lit]))
  have mkDh : ∀ {a b : DY.Bytes} {aB bB res : HwBytes},
      gamma interp' S0 gClean23209 b = bB → gamma interp' S0 gClean23209 a = aB →
      bB.length = 32 → aB.length = 32 → M b → M a → M (dhPk b) → M (dhPk a) →
      x25519DhBytesFast bB (x25519PubBytesFast aB) = res → res ∈ concrete39Lit →
      gamma interp' S0 gClean23209 (DY.X25519.agree (dhPk a) b) = res ∧
      M (DY.X25519.agree (dhPk a) b) :=
    fun {a} {b} {aB} {bB} {res} hgb hga hlb hla mb ma mpb mpa hres hmem => by
      have hlb' : (gamma interp' S0 gClean23209 b).length = 32 := by rw [hgb]; exact hlb
      have hla' : (gamma interp' S0 gClean23209 a).length = 32 := by rw [hga]; exact hla
      have hres' : x25519DhBytesFast (gamma interp' S0 gClean23209 b)
          (x25519PubBytesFast (gamma interp' S0 gClean23209 a)) = res := by rw [hgb, hga]; exact hres
      exact ⟨(gamma_agree_dhPk_real S0 gClean23209 hc0 hReal hlb' hla').trans hres',
       memoAll_agree_dhPk hc0 hReal hlb' hla' mb ma mpb mpa fun _ _ => hres'.symm ▸ p39_of_mem hmem⟩
  obtain ⟨hdh1_g, mDh1⟩ := mkDh hr0 hr10 hl0 hl10 m0 m10 mPk0 mPk10
    (by change x25519DhBytesFast hbSetup.aliceId spkBPub_23209 = _; rw [eq_spkBPk, eq_dh1])
    (by simp [concrete39Lit])
  obtain ⟨hdh2_g, mDh2⟩ := mkDh hr22 hr5 hl22 hl5 m22 m5 mPk22 mPk5
    (by change x25519DhBytesFast rngEkFast ikBPub_23209 = _; rw [eq_ikBPk, eq_dh2])
    (by simp [concrete39Lit])
  obtain ⟨hdh3_g, mDh3⟩ := mkDh hr22 hr10 hl22 hl10 m22 m10 mPk22 mPk10
    (by change x25519DhBytesFast rngEkFast spkBPub_23209 = _; rw [eq_spkBPk, eq_dh3])
    (by simp [concrete39Lit])
  obtain ⟨hdhInit_g, mDhInit⟩ := mkDh hr24 hr10 hl24 hl10 m24 m10 mPk24 mPk10
    (by change x25519DhBytesFast rngDhsFast spkBPub_23209 = _; rw [eq_spkBPk, eq_dhInit])
    (by simp [concrete39Lit])
  obtain ⟨hdhBob_g, mDhBob⟩ := mkDh h38_fast hr24 (by rw [← h38_fast, hr38]; exact hl38) hl24
    m38 m24 mPk38 mPk24
    (by change x25519DhBytesFast dhsBFast_23209 dhsAPub_23209 = _; rw [eq_dhsAPk, eq_dhBob])
    (by simp [concrete39Lit])
  have hl32_d : discontinuityBytes.length = 32 ∧ lit_dh1.length = 32 ∧ lit_dh2.length = 32 ∧
      lit_dh3.length = 32 ∧ compKyberSs0.length = 32 :=
    ⟨h32 _ (by simp [len32Lits]), h32 _ (by simp [len32Lits]), h32 _ (by simp [len32Lits]),
     h32 _ (by simp [len32Lits]), h32 _ (by simp [len32Lits])⟩
  have mIkm := memoAll_concat
    (memoAll_lit _ (by change P39 _ _ _ (_, _, discontinuityBytes); exact p39_of_mem (by simp [concrete39Lit])))
    (memoAll_concat mDh1 (memoAll_concat mDh2
      (memoAll_concat mDh3 mSs0 (by rw [hdh3_g, hss0_g]; exact p39_of_mem (by simp [concrete39Lit])))
      (p39_of_len (by rw [hdh2_g, gamma_concat, hdh3_g, hss0_g]; simp only [List.length_append]; omega)))
      (p39_of_len (by
        rw [hdh1_g, gamma_concat, gamma_concat, hdh2_g, hdh3_g, hss0_g]
        simp only [List.length_append]; omega)))
    (p39_of_len (by
      rw [gamma_literalToBytes_eq, gamma_concat, gamma_concat, gamma_concat, hdh1_g, hdh2_g, hdh3_g, hss0_g]
      have : (ofByteArray { data := Array.replicate 32 255 }).length = 32 := hl32_d.1
      simp only [List.length_append]; omega))
  have hikm_g : gamma interp' S0 gClean23209 (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32))
      (DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32)) (DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32))
      none (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2) =
      discontinuityBytes ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ compKyberSs0))) := by
    unfold DY.Libsignal.PQXDH.pqxdhIkm DY.Libsignal.PQXDH.discontinuity; dsimp only
    rw [gamma_concat, gamma_concat, gamma_concat, gamma_concat, gamma_literalToBytes_eq,
      hdh1_g, hdh2_g, hdh3_g, hss0_g]; rfl
  obtain ⟨mPqPrk, hpqPrk_g⟩ := memoDisj39_hmac hReal
    (memoAll_lit _ (p39_of_ascii (hAsc zeroSaltBytes (by simp [asciiLits])))) mIkm
    (gamma_literalToBytes_eq ..) hikm_g eq_pqPrk
  obtain ⟨⟨mRk0, _⟩, ⟨mCk0, _⟩, ⟨mPqr0, _⟩⟩ := memoDisj39_hkdf123 hReal
    "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024" mPqPrk hpqPrk_g eq_keysRk eq_keysCk eq_keysPqr
  have mkSer : ∀ {k : DY.Bytes} {pkB : HwBytes}, M k → gamma interp' S0 gClean23209 k = pkB →
      pkB.length = 32 → M (DY.Libsignal.PQXDH.serializedIk k) ∧
      gamma interp' S0 gClean23209 (DY.Libsignal.PQXDH.serializedIk k) = 0x05#8 :: pkB :=
    fun mk hkg hlen =>
      ⟨memoAll_concat (mLb 5) mk (p39_of_len (by
          rw [show DY.Libsignal.PQXDH.ecKeyType = 5 from rfl, gamma_litByte_eq, hkg]
          simp only [List.length_append, List.length_singleton]; omega)),
       by dsimp only [DY.Libsignal.PQXDH.serializedIk, DY.Libsignal.PQXDH.encodeEC,
            DY.Libsignal.PQXDH.ecKeyType]
          rw [gamma_concat, gamma_litByte_eq, hkg]; rfl⟩
  have ⟨mSerA, hSerA_g0⟩ := mkSer mPk0 (hpk0.trans eq_ikAPk) (h32 _ (by simp [len32Lits]))
  have ⟨mSerB, hSerB_g0⟩ := mkSer mPk5 (hpk5.trans eq_ikBPk) (h32 _ (by simp [len32Lits]))
  have hSerA_g : gamma interp' S0 gClean23209 stA0Pure.myIk = 0x05#8 :: lit_ikAPk := hSerA_g0
  have hSerB_g : gamma interp' S0 gClean23209 stA0Pure.peerIk = 0x05#8 :: lit_ikBPk := hSerB_g0
  obtain ⟨mStA0Prk, hstA0Prk_g⟩ := memoDisj39_hmac hReal mRk0 mDhInit (hrk0.trans eq_rk0)
    hdhInit_g eq_stA0Prk
  obtain ⟨⟨mStA0Rk, _⟩, ⟨mStA0Cks, _⟩⟩ := memoDisj39_hkdf12 hReal "WhisperRatchet" mStA0Prk
    hstA0Prk_g eq_stA0Rk eq_stA0Cks
  have mStA0Sid : M stA0Pure.sid := memoAll_concat mPk24 mRk0 (by
    rw [hpk24, eq_dhsAPk, hrk0, eq_rk0]; exact p39_of_mem (by simp [concrete39Lit]))
  have mSpqrA2B : M spqrA2B := memoAll_lit _ (p39_of_ascii (hAsc spqrA2BBytes (by simp [asciiLits])))
  have mSpqrA0 : M stA0Pure.spqr := memoAll_spqrInit mPqr0 mSpqrA2B
  have mKey0 : M key0Pure := memoAll_spqrChainKey mPqr0 mSpqrA2B
    (memoAll_lit _ (p39_of_ascii (hAsc spqrIdx1Bytes (by simp [asciiLits]))))
  have mPqMsg1 : M (pqMsg1Pure 64) := memoAll_spqrSendMsg mSpqrA0 m32
  have mSpqrA1 : M (stA1Pure 64).spqr := memoAll_spqrSendState mSpqrA0 m32
  have mSpqrB1 : M (stB1Pure 64).spqr := memoAll_spqrRecvState
    (memoAll_spqrInit mPqr0 (memoAll_lit _ (p39_of_ascii (hAsc spqrB2ABytes (by simp [asciiLits]))))) mPqMsg1
  obtain ⟨mStA1Cks, _⟩ := memoDisj39_hmac hReal mStA0Cks (mLb 2) (hstA0_cks.trans eq_cksA0)
    (gamma_litByte_eq ..) eq_stA1Cks
  obtain ⟨mSeed1, hseed1_g⟩ := memoDisj39_hmac hReal mStA0Cks (mLb 1) (hstA0_cks.trans eq_cksA0)
    (gamma_litByte_eq ..) eq_seed1
  obtain ⟨mTg40Prk, htg40_prk_g⟩ := memoDisj39_hmac hReal mKey0 mSeed1 (hkey0.trans eq_salt1)
    hseed1_g eq_tg40_prk
  obtain ⟨⟨mTg40Ck, htg40_ck_g0⟩, ⟨mTg40Mk, htg40_mk_g0⟩, ⟨mTg40Iv, htg40_iv_g0⟩⟩ :=
    memoDisj39_hkdf123 hReal "WhisperMessageKeys" mTg40Prk htg40_prk_g eq_tg40_ck eq_tg40_mk eq_tg40_iv
  have htg40_ck_g : gamma interp' S0 gClean23209
      (hkdfBlock1 (hmac key0Pure (kdfCk stA0Pure.cks).2) (lit "WhisperMessageKeys")) = lit_tg40_ck := htg40_ck_g0
  have htg40_mk_g : gamma interp' S0 gClean23209
      (hkdfBlock2 (hmac key0Pure (kdfCk stA0Pure.cks).2) (lit "WhisperMessageKeys")) = lit_tg40_mk := htg40_mk_g0
  have htg40_iv_g : gamma interp' S0 gClean23209
      (hkdfBlock3 (hmac key0Pure (kdfCk stA0Pure.cks).2) (lit "WhisperMessageKeys")) = lit_tg40_iv := htg40_iv_g0
  have mCt1 : M (encSig1Pure 64).2.ciphertext := by
    dsimp only [encSig1Pure, encSig, trMsgKeys]
    refine memoAll_symEnc hReal (by rw [htg40_ck_g]; exact h32 _ (by simp [len32Lits]))
      (by rw [htg40_iv_g, h32 _ (by simp [len32Lits])]; omega) mTg40Ck mTg40Iv m31 fun _ _ => ?_
    rw [htg40_ck_g, htg40_iv_g, hr31]; exact p39_of_len ⟨by omega, by omega⟩
  have mWire1 : M (encSig1Pure 64).2.wire :=
    memoAll_trWireMsg _ _ _ _ _ _ _ mPk24 mCt1 mPqMsg1 fun _ _ => by
      change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 (encSig1Pure 64).2.wire)
      rw [hwire1, eq_wire1]; exact p39_of_len ⟨by omega, by omega⟩
  have mMac1 : M (encSig1Pure 64).2.mac := by
    change M (DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract
      (hkdfBlock2 (hmac key0Pure (kdfCk stA0Pure.cks).2) (lit "WhisperMessageKeys"))
      (DY.Concat.concat stA0Pure.myIk (DY.Concat.concat stA0Pure.peerIk (encSig1Pure 64).2.wire))))
    have h1 := h32 _ (by simp [len32Lits] : lit_ikAPk ∈ len32Lits)
    have h2 := h32 _ (by simp [len32Lits] : lit_ikBPk ∈ len32Lits)
    exact memoAll_trunc8 (memoAll_kdf hReal mTg40Mk
      (memoAll_concat mSerA (memoAll_concat mSerB mWire1 (p39_of_len (by
        rw [hSerB_g, hwire1, eq_wire1]; simp only [List.length_append, List.length_cons]; omega)))
        (p39_of_len (by
          rw [hSerA_g, gamma_concat, hSerB_g, hwire1, eq_wire1]
          simp only [List.length_append, List.length_cons]; omega)))
      (by rw [htg40_mk_g, gamma_concat, gamma_concat, hSerA_g, hSerB_g, hwire1, eq_wire1, eq_tg40_fmac]
          exact p39_of_mem (by simp [concrete39Lit])))
      (p39_of_lt32 _ _ _ (by simp [List.length_take]))
  have mEncMsg1 : M (encMsg1Pure 64) := memoAll_concat mWire1 mMac1 (p39_of_len (by
    change (gamma interp' S0 gClean23209 (encSig1Pure 64).2.wire ++
            gamma interp' S0 gClean23209 (encSig1Pure 64).2.mac).length ≠ 32 ∧
           (gamma interp' S0 gClean23209 (encSig1Pure 64).2.wire ++
            gamma interp' S0 gClean23209 (encSig1Pure 64).2.mac).length ≠ 64
    rw [hwire1, eq_wire1, hmac1]; simp only [List.length_append]; omega))
  obtain ⟨mStBPrk, hstBPrk_g⟩ := memoDisj39_hmac hReal mStA0Rk mDhBob (hstA0_rk.trans eq_rkA0)
    hdhBob_g eq_stBPrk
  obtain ⟨⟨mStB1Rk_raw, _⟩, ⟨mStB1Cks_raw, _⟩⟩ := memoDisj39_hkdf12 hReal "WhisperRatchet" mStBPrk
    hstBPrk_g eq_rkB1 eq_cksB1
  have hLitOf_g : ∀ bs, gamma interp' S0 gClean23209 (litOf bs) = bs := fun _ => by
    unfold gamma; rw [gamma'_litOf]; rfl
  have hwMut_g : gamma interp' S0 gClean23209 wMut3_23209 = wire3Fast_n39 := by
    unfold wMut3_23209 gamma; rw [gamma'_trWireMsg]; dsimp only [node]
    have ha0 : gClean23209.addr (DY.TrWire.trWireMsg 0 (dhPk (tRnd 24 32)) 1 0
        (litOf ct3Fast_n39) (litOf pq3Fast_n39) DY.TrWire.canonicalVariation) = [] := by
      dsimp only [gClean23209]; rw [isVer4Wire_trWireMsg]; rfl
    change trWireBytes (gClean23209.addr _) _
      { version := 0, ratchetKey := gamma interp' S0 gClean23209 (dhPk (tRnd 24 32)), counter := 1,
        previousCounter := 0, ciphertext := gamma interp' S0 gClean23209 (litOf ct3Fast_n39) }
      (gamma interp' S0 gClean23209 (litOf pq3Fast_n39)) = wire3Fast_n39
    rw [ha0, hpk24, eq_dhsAPk, hLitOf_g, hLitOf_g]; exact eq_wire3
  have mLitMut : ∀ {bs : HwBytes} {y}, bs.length ≠ 32 → bs.length ≠ 64 →
      y ∈ (gamma' interp' S0 gClean23209 (litOf bs)).memo →
      P39 interp' S0 gClean23209 y ∧ (assumedInjective y.1 = true → y.2.2 ∈ inj39Bytes) := fun h32' h64' hy => by
    rw [gamma'_litOf] at hy; simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy
    exact ⟨p39_of_len ⟨h32', h64'⟩, fun hai => by rw [assumedInjective_nonInj.2.2] at hai; cases hai⟩
  have mMut3_and_inj : ∀ y ∈ (gamma' interp' S0 gClean23209 tMut3_23209).memo,
      P39 interp' S0 gClean23209 y ∧ (assumedInjective y.1 = true → y.2.2 ∈ inj39Bytes) := by
    intro y hy; unfold tMut3_23209 at hy; rw [gamma'_concat] at hy
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hw | hm
    · refine ⟨?_, fun hai => by rw [assumedInjective_nonInj.1] at hai; cases hai⟩
      change P39 _ _ _ (_, _, gamma interp' S0 gClean23209 wMut3_23209 ++
        gamma interp' S0 gClean23209 (litOf mac3Fast_n39))
      rw [hwMut_g, hLitOf_g, eq_body3]; exact p39_of_len ⟨by omega, by omega⟩
    · unfold wMut3_23209 at hw; rw [gamma'_trWireMsg] at hw
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | hrk | hct | hpq
      · refine ⟨?_, fun hai => by rw [assumedInjective_nonInj.2.1] at hai; cases hai⟩
        have hb' : (gamma' interp' S0 gClean23209 wMut3_23209).bytes = wire3Fast_n39 := hwMut_g
        unfold wMut3_23209 at hb'; rw [gamma'_trWireMsg] at hb'; dsimp only [node] at hb'
        change P39 _ _ _ (_, _, trWireBytes _ _ _ _); rw [hb']; exact p39_of_len ⟨by omega, by omega⟩
      · refine ⟨mPk24 y hrk, fun _ => ?_⟩
        rw [gamma'_dhPk_real S0 gClean23209 hReal (hr24.symm ▸ hl24)] at hrk
        simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hrk
        rcases hrk with rfl | h24'
        · change x25519PubBytesFast (gamma interp' S0 gClean23209 (tRnd 24 32)) ∈ inj39Bytes
          rw [hr24]; change dhsAPub_23209 ∈ inj39Bytes; rw [eq_dhsAPk]; simp [inj39Bytes, pk39Bytes]
        · change y ∈ (gamma' interp' S0 gClean23209 (randTerm 24 32)).memo at h24'
          rw [gamma'_randTerm_nz interp' S0 gClean23209 (by decide)] at h24'
          simp only [node, List.flatMap_nil, List.mem_singleton] at h24'; subst h24'
          change gClean23209.σ 24 32 ∈ inj39Bytes
          rw [← gamma_randTerm_nz interp' S0 gClean23209 (by decide),
            show randTerm 24 32 = tRnd 24 32 from rfl, hr24]; simp [inj39Bytes]
      · exact mLitMut (by omega) (by omega) hct
      · exact mLitMut (by omega) (by omega) hpq
    · exact mLitMut (by omega) (by omega) hm
  have hAscParty : ∀ s, s = "alice" ∨ s = "bob" → AllAscii (shiftUtf8HwBytes s) := fun s hs =>
    hAsc _ (by rcases hs with rfl | rfl <;> simp [asciiLits])
  have mStRoots : ∀ ls ∈ storedStates r0 (t9Clean 64),
      (∀ p ∈ trStateProxyRoots ls, M p) ∧
      gamma interp' S0 gClean23209 (stateAnchorPair ls).1 ∈ anchor39Keys := by
    rw [storedStates_t9Clean ha hb hopk]
    have hancA : gamma interp' S0 gClean23209 (stateAnchorPair ⟨"alice", stA0Pure⟩).1 ∈ anchor39Keys := by
      change gamma interp' S0 gClean23209 o1Pure.keys.ck ∈ anchor39Keys
      rw [hck0, eq_ck0]; simp [anchor39Keys]
    have hancB : gamma interp' S0 gClean23209 (stateAnchorPair ⟨"bob", stB1Pure 64⟩).1 ∈ anchor39Keys := by
      change gamma interp' S0 gClean23209 (cB'Pure 64).chainKey ∈ anchor39Keys
      rw [cB'Pure_chainKey_eq, hstA1_cks, eq_cksA1]; simp [anchor39Keys]
    intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · refine ⟨memoDisj39_proxyRoots hAscParty _ (Or.inl rfl) (Or.inr rfl)
        (fun _ hc => by simp [stA0Pure, aliceSt] at hc; subst hc; decide) (fun _ ht => by
          simp only [stA0Pure, aliceSt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
          exacts [mSerA, mSerB, mStA0Rk, m24, mStA0Cks, mStA0Sid, mSpqrA0, mPk10, mCk0]), hancA⟩
    · refine ⟨memoDisj39_proxyRoots hAscParty _ (Or.inl rfl) (Or.inr rfl)
        (fun _ hc => by simp [stA1Pure, encSt, stA0Pure, aliceSt] at hc; subst hc; decide) (fun _ ht => by
          simp only [stA1Pure, encSt, stA0Pure, aliceSt, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
          exacts [mSerA, mSerB, mStA0Rk, m24, mStA1Cks, mStA0Sid, mSpqrA1, mPk10, mCk0]), hancA⟩
    · refine ⟨memoDisj39_proxyRoots hAscParty _ (Or.inr rfl) (Or.inl rfl)
        (fun _ hc => by simp [stB1Pure, cB'Pure] at hc; subst hc; decide) (fun _ ht => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht
          rcases ht with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨c, hc, hcm⟩
          · exact mSerB
          · exact mSerA
          · exact stB1_field_eqs.1.symm ▸ mStB1Rk_raw
          · exact m38
          · exact stB1_field_eqs.2.1.symm ▸ mStB1Cks_raw
          · exact stB1_field_eqs.2.2.symm ▸ mStA0Sid
          · exact mSpqrB1
          · simp only [stB1Pure, List.mem_singleton] at hc; subst hc
            rcases hcm with rfl | rfl; exacts [mPk24, cB'Pure_chainKey_eq 64 ▸ mStA1Cks]), hancB⟩
  have hPk38_lit : gamma interp' S0 gClean23209 (dhPk (tRnd 38 32)) = lit_dhsBPk := by
    rw [gamma_dhPk_real S0 gClean23209 hReal (by rw [hr38]; exact hl38), h38_fast, eq_dhsBPk]
  have hpk22' : gamma interp' S0 gClean23209 (dhPk (tRnd 22 32)) = ekAPub_23209 := hpk22
  have hDhInPk : ∀ s ∈ n39DhKeys, gamma interp' S0 gClean23209 (dhPk s) ∈ pk39Bytes := fun s hs => by
    simp only [n39DhKeys, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hpk0, eq_ikAPk]; simp [pk39Bytes]
    · rw [hpk5, eq_ikBPk]; simp [pk39Bytes]
    · rw [hpk10, eq_spkBPk]; simp [pk39Bytes]
    · rw [hpk22', eq_ekPk]; simp [pk39Bytes]
    · rw [hpk24, eq_dhsAPk]; simp [pk39Bytes]
    · rw [hPk38_lit]; simp [pk39Bytes]
  have hDhInj : ∀ s₁ ∈ n39DhKeys, ∀ s₂ ∈ n39DhKeys,
      gamma interp' S0 gClean23209 (dhPk s₁) = gamma interp' S0 gClean23209 (dhPk s₂) → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hgam
    simp only [n39DhKeys, List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | ((try rw [hpk0, eq_ikAPk] at hgam); (try rw [hpk5, eq_ikBPk] at hgam)
         (try rw [hpk10, eq_spkBPk] at hgam); (try rw [hpk22', eq_ekPk] at hgam)
         (try rw [hpk24, eq_dhsAPk] at hgam); (try rw [hPk38_lit] at hgam)
         exact absurd (congrArg List.head? hgam) (by decide))
  have hAllMemo : ∀ y ∈ (prefixTerms r0 (t9Clean 64) (visClean5 64) ++ [tMut3_23209]).flatMap
        (fun t => (gamma' interp' S0 gClean23209 t).memo), P39 interp' S0 gClean23209 y := by
    intro y hy; rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht
      rw [sendTerms_visClean5, storedSecrets_t9Clean, plaintextTerms_visClean5] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
        rcases hsend with rfl | rfl | rfl; exacts [mPk22 y hmy, mCt0 y hmy, mEncMsg1 y hmy]
      · rcases serialize_localTR_memo interp' S0 gClean23209 ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsuf⟩
        · exact (mStRoots ls hls).1 p hp y hmp
        · exact ⟨fun e he heq => not_isSuffix_of_not_hasInfix (hExAnc e he _ (mStRoots ls hls).2) (heq ▸ hsuf),
            Or.inl fun hpk => not_isSuffix_of_not_hasInfix
              ((hInjEx y.2.2 (List.mem_append_left _ hpk)).1.1.2 _ (mStRoots ls hls).2) hsuf⟩
      · have hPq := fun (ls : DY.PersistentLocalState.LocalState PQXDHState)
            (hp : ls.participant = "alice" ∨ ls.participant = "bob") (hm : M ls.state.sk)
            (ha' : gamma interp' S0 gClean23209 ls.state.sk ∈ anchor39Keys) =>
          memoAll_serialize_pqxdh ls p39_of_lt32
            (p39_of_ascii (by rw [ofByteArray_toUTF8_eq_shift]; exact hAscParty _ hp)) hm fun _ _ bs hsuf =>
              ⟨(fun e he heq => by
                 have h1 := hExAnc e he _ ha'; rw [hasInfix_of_isInfix (heq ▸ hsuf.isInfix)] at h1; cases h1),
               Or.inl (fun hpk => by
                 have h1 := (hInjEx bs (List.mem_append_left _ hpk)).1.1.2 _ ha'
                 rw [hasInfix_of_isInfix hsuf.isInfix] at h1; cases h1)⟩
        simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at hsec
        rcases hsec with rfl | rfl | rfl | rfl
        · exact hPq _ (Or.inl rfl) m0 (by change gamma interp' S0 gClean23209 (tRnd 0 32) ∈ _; rw [hr0]; simp [anchor39Keys]) y hmy
        · exact hPq _ (Or.inr rfl) m5 (by change gamma interp' S0 gClean23209 (tRnd 5 32) ∈ _; rw [hr5]; simp [anchor39Keys]) y hmy
        · exact hPq _ (Or.inr rfl) m10 (by change gamma interp' S0 gClean23209 (tRnd 10 32) ∈ _; rw [hr10]; simp [anchor39Keys]) y hmy
        · exact hPq _ (Or.inr rfl) m16 (by change gamma interp' S0 gClean23209 (tRnd 16 64) ∈ _; rw [hr16]; simp [anchor39Keys]) y hmy
      · rw [List.mem_singleton] at hpt; subst hpt; exact m31 y hmy
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy_new
      exact (mMut3_and_inj y hy_new).1
  have hInjDisj : ∀ {b : HwBytes}, b ∈ inj39Bytes →
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ (e.2.2 <:+ b)) ∧
      (∀ ls ∈ storedStates r0 (t9Clean 64),
        ¬ ((gamma interp' S0 gClean23209 (stateAnchorPair ls).1 ++
            gamma interp' S0 gClean23209 (stateAnchorPair ls).2) <:+ b)) ∧
      b.length ≠ 1 ∧ (∀ lb ∈ shiftPqxdhSerNameBytes, b ≠ lb) := by
    intro b hb_in; have h1 := hInjEx b hb_in
    refine ⟨fun e he hsub => ?_, fun ls hls => not_isSuffix_of_not_hasInfix (h1.1.1.2 _ (mStRoots ls hls).2),
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
    have h2 := eq_false_of_not_eq_true (h1.1.1.1 e he)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2; exact h2 hdrop
  refine ⟨⟨fun e he y hy => (hAllMemo y (by rw [List.flatMap_append]; exact hy)).1 e he,
    fun e he ls hls => not_isSuffix_of_not_hasInfix (hExAnc e he _ (mStRoots ls hls).2),
    fun e₁ he₁ e₂ he₂ hsub => by
      have h1 := hExPair e₁ he₁ e₂ he₂
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
      · exact ⟨h1a, h1b, h1c⟩
      · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub; have hf := eq_false_of_not_eq_true h
        rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at hf; exact absurd hdrop hf,
    fun e he => ⟨bne_iff_ne.mp (hExLit e he).1, fun lb hlb => bne_iff_ne.mp ((hExLit e he).2 lb hlb)⟩,
    fun y hy hinj => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
      exact hInjDisj ((mMut3_and_inj y hy).2 hinj)⟩,
   ⟨fun s hs y hy hbytes => by
      rcases (hAllMemo y hy).2 with hnot | ⟨s', hs', heq_b, heq_sh⟩
      · exact absurd (hbytes ▸ hDhInPk s hs) hnot
      · rw [hDhInj s hs s' hs' (hbytes.trans heq_b), heq_sh],
    fun s₁ hs₁ s₂ hs₂ hbytes => by rw [hDhInj s₁ hs₁ s₂ hs₂ hbytes],
    fun s hs => hInjDisj (List.mem_append_left _ (hDhInPk s hs))⟩⟩

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesHelper
