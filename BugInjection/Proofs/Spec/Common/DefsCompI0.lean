/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Statement
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import Symbolic.Proofs.SpecLemmas.ByteSpecs
public import Symbolic.Proofs.SpecLemmas.ImageSymbolsProofDefs
public import Symbolic.Proofs.SpecLemmas.ExternInterpretationProofDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
public import Symbolic.Proofs.Swarm.CREF.TRView
public import BugInjection.Proofs.Spec.CliExec.CompHooks0

/-!
# Frozen Table-Driven Interpretation for Composed Witnesses

Re-exports the image-free table-driven `ExternInterpretation` `compI0` from `CompHooks0.Interp0`
under `Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0`, together with the universal Kyber
decapsulation-of-encapsulation lemma and refinement compatibility abbreviations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0

export Symbolic.BugInjection.Proofs.CliExec.CompHooks0.Interp0 (
  bytesToNat compTag4 compTag4Ipad compTag4Opad compShaMix28 compDefaultSha256 compHmacMix28
  compDefaultHmac compDefaultPub compDefaultDh compEkAPub compEkATorsion compPubOfIdx
  compPubOfOpt compSecretIdx compPointIdxOfU compPointIdx compDhByIdx compLookupPub compLookupDh
  compLookupTorsion aesSwapPair xorHeadD7 compAesPt0 compAesK0 compAesIv0 compAesCt0 compAesPt1
  compAesK1 compAesIv1 compAesCt1 compAesPt2 compAesK2 compAesIv2 compAesCt2 compAesPt3 compAesK3
  compAesIv3 compAesCt3 compAesA0 compAesB0 compAesA1 compAesB1 compAesA2 compAesB2 compAesA3
  compAesB3 compAesBlock compAesInvBlock compAesPerm compAesDec compDefaultKyberCt
  compDefaultKyberSs compKyberE0 compKyberCt0 compKyberSs0 compKyberE1 compKyberCt1 compKyberSs1
  compKyberE2 compKyberCt2 compKyberSs2 compKyberEncaps compKyberDecaps compToEdIn0 compToEdOut0
  compToEdIn1 compToEdOut1 compToEdIn2 compToEdOut2 compToEdwards compTorsionFree
  compEdwardsCompress compEdwardsNeg compDoubleScalarMul compScalarModOrder
  compScalarModOrderWide compMlkem768FromSeed compHmac compSha512Rows compSha512 compSha256Rows
  compSha256 compOtherExtern compI0
)

end Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0

abbrev DY.Libsignal.Composed.Refinement.KyberMismatch
    (interpretation : CryptoProofLib.Refinement.ExternInterpretation)
    (r : DY.Libsignal.Composed.Refinement.ProtocolSetup)
    (p : DY.Libsignal.Composed.Refinement.PreKeyFields) : Prop :=
  ∃ e ct ss,
    e.length = 32 ∧
    p.kyberCiphertext = some (DY.Libsignal.Composed.Refinement.kyberKey ct) ∧
    DY.Libsignal.Composed.Refinement.kyberEncapsBytes interpretation r e = some (ct, ss) ∧
    DY.Libsignal.Composed.Refinement.kyberDecapsBytes interpretation r ct ≠ some ss

theorem DY.Libsignal.Composed.Refinement.KyberMismatchOn.toKyberMismatch
    {interpretation : CryptoProofLib.Refinement.ExternInterpretation}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {g : DY.Libsignal.Composed.Refinement.Ghost}
    {p : DY.Libsignal.Composed.Refinement.PreKeyFields}
    {x : DY.Libsignal.Composed.Refinement.PreKeyRep}
    (h : DY.Libsignal.Composed.Refinement.KyberMismatchOn interpretation r S g p x) :
    DY.Libsignal.Composed.Refinement.KyberMismatch interpretation r p := by
  obtain ⟨eTerm, ct, ss, _, hlen, hpct, henc, hdec⟩ := h
  exact ⟨DY.Libsignal.Composed.Refinement.gamma interpretation S g eTerm, ct, ss, hlen, hpct, henc, hdec⟩

namespace Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol)

private theorem leBytes_length_aux : ∀ (k v : Nat), (leBytes k v).length = k
  | 0, _ => rfl
  | k + 1, _ => by simp [leBytes, leBytes_length_aux k]

private theorem compKyberCt0_len : compKyberCt0.length = 1568 := leBytes_length_aux 1568 _
private theorem compKyberCt1_len : compKyberCt1.length = 1568 := leBytes_length_aux 1568 _
private theorem compKyberCt2_len : compKyberCt2.length = 1568 := leBytes_length_aux 1568 _
private theorem compDefaultKyberCt_len : compDefaultKyberCt.length = 1568 := List.length_replicate

private theorem compKyberCt1_ne_ct0 : (compKyberCt1 == compKyberCt0) = false :=
  Bool.eq_false_iff.mpr fun h => by have := congrArg List.head? (eq_of_beq h); revert this; decide
private theorem compKyberCt2_ne_ct0 : (compKyberCt2 == compKyberCt0) = false :=
  Bool.eq_false_iff.mpr fun h => by have := congrArg List.head? (eq_of_beq h); revert this; decide
private theorem compKyberCt2_ne_ct1 : (compKyberCt2 == compKyberCt1) = false :=
  Bool.eq_false_iff.mpr fun h => by have := congrArg List.head? (eq_of_beq h); revert this; decide
private theorem compDefaultKyberCt_ne_ct0 : (compDefaultKyberCt == compKyberCt0) = false :=
  Bool.eq_false_iff.mpr fun h => by have := congrArg List.head? (eq_of_beq h); revert this; decide
private theorem compDefaultKyberCt_ne_ct1 : (compDefaultKyberCt == compKyberCt1) = false :=
  Bool.eq_false_iff.mpr fun h => by have := congrArg List.head? (eq_of_beq h); revert this; decide
private theorem compDefaultKyberCt_ne_ct2 : (compDefaultKyberCt == compKyberCt2) = false :=
  Bool.eq_false_iff.mpr fun h => by have := congrArg List.head? (eq_of_beq h); revert this; decide

private theorem take_append_eq_len {α : Type} {l1 l2 : List α} {n : Nat} (h : l1.length = n) :
    (l1 ++ l2).take n = l1 := by subst h; exact List.take_left
private theorem drop_append_eq_len {α : Type} {l1 l2 : List α} {n : Nat} (h : l1.length = n) :
    (l1 ++ l2).drop n = l2 := by subst h; exact List.drop_left

theorem compKyberDecaps_encaps_univ (e : HwBytes) :
    compKyberDecaps ((compKyberEncaps e).take 1568) = (compKyberEncaps e).drop 1568 := by
  unfold compKyberEncaps
  split
  · rw [take_append_eq_len compKyberCt0_len, drop_append_eq_len compKyberCt0_len]; simp [compKyberDecaps]
  · split
    · rw [take_append_eq_len compKyberCt1_len, drop_append_eq_len compKyberCt1_len]
      simp [compKyberDecaps, compKyberCt1_ne_ct0]
    · split
      · rw [take_append_eq_len compKyberCt2_len, drop_append_eq_len compKyberCt2_len]
        simp [compKyberDecaps, compKyberCt2_ne_ct0, compKyberCt2_ne_ct1]
      · rw [take_append_eq_len compDefaultKyberCt_len, drop_append_eq_len compDefaultKyberCt_len]
        simp [compKyberDecaps, compDefaultKyberCt_ne_ct0, compDefaultKyberCt_ne_ct1, compDefaultKyberCt_ne_ct2]

theorem not_kyberMismatch_of_compKyber (i : ExternInterpretation)
    (henc_eq : ∀ pk rand, i kyberEncapsSymbol [pk, rand] = some (compKyberEncaps rand))
    (hdec_eq : ∀ sk ct, i kyberDecapsSymbol [sk, ct] = some (compKyberDecaps ct))
    (r : DY.Libsignal.Composed.Refinement.ProtocolSetup)
    (p : DY.Libsignal.Composed.Refinement.PreKeyFields) :
    ¬ DY.Libsignal.Composed.Refinement.KyberMismatch i r p := by
  rintro ⟨e, ct, ss, _, _, henc, hdec⟩
  unfold DY.Libsignal.Composed.Refinement.kyberEncapsBytes at henc
  rw [henc_eq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at henc
  obtain ⟨hct, hss⟩ := henc
  unfold DY.Libsignal.Composed.Refinement.kyberDecapsBytes at hdec
  rw [hdec_eq] at hdec
  apply hdec
  rw [← hct, ← hss, compKyberDecaps_encaps_univ]

theorem not_kyberMismatchOn_of_compKyber (i : ExternInterpretation)
    (henc_eq : ∀ pk rand, i kyberEncapsSymbol [pk, rand] = some (compKyberEncaps rand))
    (hdec_eq : ∀ sk ct, i kyberDecapsSymbol [sk, ct] = some (compKyberDecaps ct))
    (r : DY.Libsignal.Composed.Refinement.ProtocolSetup)
    (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics)
    (g : DY.Libsignal.Composed.Refinement.Ghost)
    (p : DY.Libsignal.Composed.Refinement.PreKeyFields)
    (x : DY.Libsignal.Composed.Refinement.PreKeyRep) :
    ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn i r S g p x :=
  fun h => not_kyberMismatch_of_compKyber i henc_eq hdec_eq r p h.toKyberMismatch

theorem not_kyberMismatch_compI0_univ
    (r : DY.Libsignal.Composed.Refinement.ProtocolSetup)
    (p : DY.Libsignal.Composed.Refinement.PreKeyFields) :
    ¬ DY.Libsignal.Composed.Refinement.KyberMismatch compI0 r p :=
  not_kyberMismatch_of_compKyber compI0 (fun _ _ => rfl) (fun _ _ => rfl) r p

theorem not_kyberMismatchOn_compI0_univ
    (r : DY.Libsignal.Composed.Refinement.ProtocolSetup)
    (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics)
    (g : DY.Libsignal.Composed.Refinement.Ghost)
    (p : DY.Libsignal.Composed.Refinement.PreKeyFields)
    (x : DY.Libsignal.Composed.Refinement.PreKeyRep) :
    ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn compI0 r S g p x :=
  not_kyberMismatchOn_of_compKyber compI0 (fun _ _ => rfl) (fun _ _ => rfl) r S g p x

end Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0

abbrev DY.Libsignal.Refinement.CryptoEquationsHold := DY.Libsignal.Refinement.ExternCryptoLawsHold
abbrev DY.Libsignal.PQXDH.Refinement.X25519PubTorsionShiftsRejected := DY.Libsignal.PQXDH.Refinement.X25519TorsionShiftsRejected
abbrev DY.Libsignal.Composed.Refinement.Records := DY.Libsignal.Composed.Refinement.ProtocolSetup
abbrev DY.Libsignal.Composed.Refinement.RecordsWF := DY.Libsignal.Composed.Refinement.ProtocolSetupWF
abbrev DY.Libsignal.Composed.Refinement.Sem := DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics
abbrev DY.Libsignal.Composed.Refinement.BobStartCollision := DY.Libsignal.Composed.Refinement.BobSessionStartCollidesOrImplicitRejects
abbrev DY.Libsignal.Composed.CEvent := DY.Libsignal.Composed.ComposedEvent
abbrev Symbolic.BugInjection.Records := DY.Libsignal.Composed.Refinement.ProtocolSetup
abbrev DY.X25519.x25519Key := DY.X25519.normalizeX25519Key
abbrev DY.Spqr.spqrIdx := DY.Spqr.encodeSpqrIndexTerm
abbrev DY.Libsignal.TripleRatchet.TRState.sinfo (st : DY.Libsignal.TripleRatchet.TRState) (me : DY.Participant) := st.sessionInfo me
namespace DY.Libsignal.Composed.Refinement
abbrev Compat := GhostAndSemMatchSetup
abbrev OwnSaltMacCollision := MacTagForgeryOrCollision
abbrev Kind := VisEventKind
abbrev Kind.rng := VisEventKind.rng
abbrev Kind.send := VisEventKind.send
abbrev Kind.recv := VisEventKind.recv
abbrev Kind.pt := VisEventKind.pt
abbrev Kind.accept := VisEventKind.accept
abbrev Kind.leak := VisEventKind.leak
abbrev G := ConcretizedTerm
abbrev ConcretizedTerm.val := ConcretizedTerm.bytes
abbrev uOf := x25519UCoord
abbrev gRandom := concretizeRandom
abbrev gLit0 := concretizeLit
abbrev gConcat0 := concretizeConcat
abbrev gDhPk := concretizeDhPk
abbrev gDh := concretizeDh
abbrev gKdf0 := concretizeKdf
abbrev gSym0 := concretizeSym
abbrev gTrunc0 := concretizeTrunc
abbrev gVariant0 := concretizeVariant
abbrev gTrWire0 := concretizeTrWire
abbrev gKemPk := concretizeKemPk
abbrev gKemEncap := concretizeKemEncap
abbrev gKemSS := concretizeKemSS
abbrev gKemRej := concretizeKemRej
abbrev gVk := concretizeVk
abbrev gSign := concretizeSign
abbrev gSpqrInit := concretizeSpqrInit
abbrev gSpqrSendState := concretizeSpqrSendState
abbrev gSpqrSendKey := concretizeSpqrSendKey
abbrev gSpqrSendMsg := concretizeSpqrSendMsg
abbrev gSpqrRecvState := concretizeSpqrRecvState
abbrev gSpqrRecvKey := concretizeSpqrRecvKey
abbrev gSpqrChainKey := concretizeSpqrChainKey
abbrev gAll := concretizeAll
end DY.Libsignal.Composed.Refinement
