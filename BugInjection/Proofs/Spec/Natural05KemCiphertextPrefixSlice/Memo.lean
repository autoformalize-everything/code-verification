/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import DY.Bytes.Basic
public import DY.Trace.Basic
public import DY.EquationalTheory.Concat
public import DY.EquationalTheory.DiffieHellman
public import DY.EquationalTheory.Literal
public import Symbolic.Specifications.Model.EquationalTheory.Spqr
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
public import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Defs
public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
import DY.ALaCarte.Basic
import DY.Actions.PersistentLocalState
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Trace23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Real-Primitive Call-2 Non-Collision Proof (`Memo`) for `natural-05-kem-ciphertext-prefix-slice`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Memo

attribute [local irreducible] Symbolic.BugInjection.hexBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (HandshakeKeys agree errToOption pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TRState computeMac consumeMessageKey createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 kdfCk lit
   litByte parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost GhostAndSemMatchSetup
   OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup Step VisEntry bobTrials ecKey gamma
   gamma' getMessageSentAt_attackerKnows honestSaltsOf kyberDecapsBytes kyberKey lastSent litOf
   node ofByteArray parsePreKeyWire plaintextTerms preKeyRepresentationsOn preKeySpqrIndex
   randTerm runTrace secretBytes setupPublic setupSecret spqrKeyBytes storedSecrets storedStates
   trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli NextEventCollides RealPrimsMatch)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberPk)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encSt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (CliSetupMatchesRealPinnedN05 msg38N05Fast msg38_n05 msg38_n05_eq_fast n05DefaultRejKey setup)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
  (explains_clean2_23209_real pubBytes_aliceId_23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (gClean23209 gamma_gClean23209_enc1 gamma_gClean23209_o1 gamma_gClean23209_pks
   gamma_gClean23209_rands ghostAndSemMatchSetup_gClean23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (not_readCollisionCli_ssClean2_23209_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec cert_pSent23209_props ct0_23209 dhsAPub_23209 ekAPub_23209
   hbSetup ikAPub_23209 mac1_23209 parse_sentWireFast pqMsg1_23209 spqrA2BBytes spqrIdx1Bytes
   wire1_23209)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_kemPk gamma'_kemRejKey gamma_concat gamma_litOf_eq hkdfBlock1Fast hkdfBlock2Fast
   hkdfBlock3Fast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers assumedInjective_kemRejKey computeTrMacFast gamma_computeMac_trMsgKeys_real
   gamma_literalToBytes_eq listCovers_mono noCandCollisionHsBool not_kyberMismatchOn_of_view_none
   not_macTagForgeryOrCollision_nil not_macTagForgeryOrCollision_of_ne
   not_memoCollisionOn_of_candHsBool whisperMessageKeysBytes)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (InDag RealCoins38 adFast adTailFast allDagCands38 anchorSfxs38 anchorSfxs38Of
   anchors_mem_anchorSfxs38 b0Bytes canonicalOut canonicalStA coreSingleCands38 dh1Fast dh2Fast
   dh3Fast dh4Fast dhsBytes encHmacFast encMacFast ff32Bytes hbAliceId hbBobId hbSpk
   hkdf123CandsOf hkdf12CandsOf inDag_agreeDhPk inDag_concat inDag_core38 inDag_kdf inDag_litBytes
   inDag_litOf inDag_mono inDag_trunc8 listCovers_flatMap_of_forall listCovers_mem_cons
   listCovers_proxyRoots38 listCovers_union myIkFast ofByteArray_toUTF8_eq peerIkFast pk0Fast
   pk10Fast pk5Fast pkDhsFast pkEkFast pqxdhLabelBytes proxyRoots38 sentWireInnerBytes shapeFn38
   termOfTag38 trStateProxyRoots_sub_proxyRoots38 whisperMsgKeysBytes whisperRatchetBytes
   zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma_spqrChainKey_real spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (eq_cons_tail_of_head? getMessageSentAt_le honestSaltsOf_ssClean2 lastSent_t5_t6Clean m1Clean_props
   plaintextTerms_visClean2 r0 runTrace_ssClean2 sendTerms_visClean2 setupPublic_eq_r0
   setupSecret_eq_r0 spqrHeaded_computeMac ssClean2 storedSecrets_t6Clean storedStates_t6Clean
   t5_sent_25_26 t6Clean visClean2)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (encMsg1Pure encSig1Pure key0Pure o1Pure pqMsg1Pure stA0Pure stA1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
  (pqSecrets7003 symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
  (compKyberCt0Lit compKyberCt0_eq dh1Fast_eq dh1Lit dh2Fast_eq dh2Lit dh3Fast_eq dh3Lit
   dh4Fast_eq dh4Lit pk0Fast_eq pk0Lit pk5Fast_eq pk5Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
  (sentWireInnerLit sentWireInner_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
  (akMkFast_eq encSaltFast_eq encSaltLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (adLit adTailLit allDagCands38_eq anchorSfxs38_eq encHmacLit)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (setupPublic_0_bridge setupPublic_2_bridge spqrRecv_spqrInit_spqrB2A_eq_bridge
   spqrSend_spqrInit_key_eq view_pack_none)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_nextEventCollides_accepted_prekey not_preKeyStartCollidesOrRejects_of_clean)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux (not_knownBaseKeyOn_of_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (agree_comm aliceSt createChain_comm encSig parse_encMsg)

section HexElab
open Lean (Expr mkApp mkApp2 mkApp3 mkConst mkNatLit)

private meta def hexNib (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10 else 0

private meta def mkByteListFromHex (s : String) : Expr := Id.run do
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut acc := mkApp (mkConst ``List.nil [0]) bv8
  let arr := s.toByteArray; let n := arr.size / 2
  for idx in [0:n] do
    let r := n - 1 - idx
    let hi := hexNib (Char.ofNat (arr.get! (2 * r)).toNat)
    let lo := hexNib (Char.ofNat (arr.get! (2 * r + 1)).toNat)
    acc := mkApp3 (mkConst ``List.cons [0]) bv8
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit (16 * hi + lo))) acc
  return acc

end HexElab

local elab "fast_hex " s:str : term => return mkByteListFromHex s.getString

/-! ## 1. Shared N05 Implicit-Reject Key Schedule Terms, Literals, and `InDag` Bundle -/

@[expose] def ctN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  DY.Concat.concat (canonicalOut tr₁).ct (litOf [0x42#8])
@[expose] def rejN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  DY.PQKem.kemRejKey (randTerm 16 64) (ctN05Term tr₁)
@[expose] def ikmN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  pqxdhIkm (agree (dhPk (randTerm 10 32)) (randTerm 0 32))
    (agree (dhPk (randTerm 5 32)) (randTerm tr₁.length 32))
    (agree (dhPk (randTerm 10 32)) (randTerm tr₁.length 32)) none (rejN05Term tr₁)
@[expose] def keysN05Term (tr₁ : ExecTrace) : HandshakeKeys := pqxdhKdf (ikmN05Term tr₁)
@[expose] def chN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  (createChain (keysN05Term tr₁).rk (dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32)).2
@[expose] def cks1N05Term (tr₁ : ExecTrace) : DY.Bytes := (kdfCk (chN05Term tr₁)).1
@[expose] def seedN05Term (tr₁ : ExecTrace) : DY.Bytes := (kdfCk (chN05Term tr₁)).2
@[expose] def saltN05Term (tr₁ : ExecTrace) : DY.Bytes :=
  DY.Spqr.spqrChainKey (keysN05Term tr₁).pqr spqrA2B (DY.Spqr.spqrIdx 1)

@[expose] def termOfTagN05 (tr₁ tr₂ : ExecTrace) (cl tag : Nat) : DY.Bytes :=
  if tag ≤ 42 then termOfTag38 tr₁ tr₂ cl tag
  else
    let o := canonicalOut tr₁; let stA := canonicalStA tr₁
    let dh4 := agree (dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32)
    let prk := DY.KdfExtract.kdfExtract zeroSalt (ikmN05Term tr₁)
    let chPrk := DY.KdfExtract.kdfExtract (keysN05Term tr₁).rk dh4
    let chRk := hkdfBlock1 chPrk (lit "WhisperRatchet")
    let encSalt0 := DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)
    let wmkInfo := lit "WhisperMessageKeys"
    let ad := DY.Concat.concat stA.myIk
      (DY.Concat.concat stA.peerIk (encWire tr₂ stA cl (tr₂.length + 2)))
    let zPrk := DY.KdfExtract.kdfExtract DY.Spqr.zeroKey (seedN05Term tr₁)
    let zMk := hkdfBlock2 zPrk wmkInfo; let zHmac := DY.KdfExtract.kdfExtract zMk ad
    let aPrk := DY.KdfExtract.kdfExtract encSalt0 (seedN05Term tr₁)
    let aMk := hkdfBlock2 aPrk wmkInfo; let aHmac := DY.KdfExtract.kdfExtract aMk ad
    match tag with
    | 50 => prk | 51 => (keysN05Term tr₁).rk | 52 => (keysN05Term tr₁).ck
    | 53 => (keysN05Term tr₁).pqr | 54 => chPrk | 55 => chRk | 56 => chN05Term tr₁
    | 57 => cks1N05Term tr₁ | 58 => seedN05Term tr₁
    | 60 => zPrk | 61 => hkdfBlock1 zPrk wmkInfo | 62 => zMk
    | 63 => hkdfBlock3 zPrk wmkInfo | 64 => zHmac | 65 => DY.Trunc.trunc8 zHmac
    | 70 => aPrk | 71 => hkdfBlock1 aPrk wmkInfo | 72 => aMk
    | 73 => hkdfBlock3 aPrk wmkInfo | 74 => aHmac | 75 => DY.Trunc.trunc8 aHmac
    | _ => litOf []

@[expose] def shapeFnN05 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr₁ tr₂ : ExecTrace) (cl tag : Nat) : DY.Bytes :=
  (gamma' interp S g (termOfTagN05 tr₁ tr₂ cl tag)).shape

theorem ctN05_view_encap_none (tr₁ : ExecTrace) :
    (ctN05Term tr₁).view? DY.PQKem.Encap.SubF = none := by
  dsimp only [ctN05Term, DY.Concat.concat]
  exact view_pack_none (F₁ := DY.Concat.Concat.SubF) (F₂ := DY.PQKem.Encap.SubF) _ (by decide)

theorem errToOption_kemDecap_ctN05 (tr₁ : ExecTrace) :
    errToOption (DY.PQKem.kemDecap (randTerm 16 64) (ctN05Term tr₁)) = none := by
  unfold DY.PQKem.kemDecap DY.PQKem.instCanPQKemBytes; dsimp only
  rw [ctN05_view_encap_none]; rfl

@[expose] def n05Ikm3Lit : HwBytes := dh3Lit ++ zeroSaltBytes
@[expose] def n05Ikm2Lit : HwBytes := dh2Lit ++ n05Ikm3Lit
@[expose] def n05Ikm1Lit : HwBytes := dh1Lit ++ n05Ikm2Lit
@[expose] def n05IkmLit : HwBytes := ff32Bytes ++ n05Ikm1Lit
@[expose] def n05PrkLit : HwBytes := fast_hex "f664b26476614d22214f648da083876b83937d150814d0a51b78d61e5da8ac2c"
@[expose] def n05RkLit : HwBytes := fast_hex "90ef27d172683dd952c78d1a3535211c5e2176b9911aca68f5b392972a3052f9"
@[expose] def n05CkLit : HwBytes := fast_hex "7046db34483daaf2f493f7ea6e5f09ccb43096b1079fbe00a8e3ce29b47e7a71"
@[expose] def n05PqrLit : HwBytes := fast_hex "29543a7bd86c0873461e943e59064fddd731cc3c0f050dca9d77f38e0ba8c6d7"
@[expose] def n05ChPrkLit : HwBytes := fast_hex "c48856bf390876e2beb23665333a60b3b4f74f166cd67436e0754dc7cbbcea3d"
@[expose] def n05ChRkLit : HwBytes := fast_hex "c3809cb6c0f716a722459caeabf40216596b3b11a3d398d0eb1db083eb496222"
@[expose] def n05ChLit : HwBytes := fast_hex "06fde9a596f7e7786dfd67fbc5089e9d81637f67e577a95f0eecb6a094b9c764"
@[expose] def n05Cks1Lit : HwBytes := fast_hex "dfd8f9df97da230c4bb9feae3e455468006a5f25b012c1317472e6d079ce8660"
@[expose] def n05SeedLit : HwBytes := fast_hex "d2e26e458004a38b27f70a16e2a1eb7d764ccaf4c809932ebf7aa63869d5424f"
@[expose] def n05SaltLit : HwBytes := fast_hex "a1dc73421fb8a4d88d0e0db21dbd1f639aecd56788d4d05cb7e7a3430f7f02b0"
@[expose] def n05ZPrkLit : HwBytes := fast_hex "bd71a278f6c4bfa80853fc5dd6564b234a377c840e8b87990239eea3e8060a86"
@[expose] def n05ZCkLit : HwBytes := fast_hex "a8230ee74d8af2992a76ba3dc0e2d3be1746a2e5842ae5642838578a327eba2d"
@[expose] def n05ZMkLit : HwBytes := fast_hex "a856d9e535622c5ed3ba54fcda9d4e1edba34dede5a10677a3e5bfd6d29f6e32"
@[expose] def n05ZIvLit : HwBytes := fast_hex "31bbdc419850c686adce97bf7d787977214f9d558def69648dee8a49ac28422d"
@[expose] def n05ZHmacLit : HwBytes := fast_hex "904c2bd7b70033ec956c22ef2ee7b58c91253c0450ef93df63050d5444f29681"
@[expose] def n05APrkLit : HwBytes := fast_hex "a40f85f811ffbd462fdfd63e40248878b2bad0c0f2e14e6124228dea7b3abcc6"
@[expose] def n05ACkLit : HwBytes := fast_hex "f9eb8d7fce5cd13d33d20c69b39b08a9e74bbbb16d199754e1cde5cc14f95474"
@[expose] def n05AMkLit : HwBytes := fast_hex "0fbfefae754fb925d592836357e598559d6d1ed5c4c653489f0d3d1449017a16"
@[expose] def n05AIvLit : HwBytes := fast_hex "f207c139199d0713abcadd348b92bfc61974dd50b8c7ae6aedf0d66db4ec6268"
@[expose] def n05AHmacLit : HwBytes := fast_hex "7b008fb980d08a07274be6dbad1c4b2e583edc5b08b98e9010330822aa97faa2"

@[expose] def n05ExtraSinglesLit : List CandEntry :=
  let mk s ai b : CandEntry := { shapeTag := s, ai := ai, isPt := false, bytes := b }
  [ mk 0 false [0x42#8], mk 0 false (compKyberCt0Lit ++ [0x42#8]),
    mk 0 false n05Ikm3Lit, mk 0 false n05Ikm2Lit, mk 0 false n05Ikm1Lit, mk 0 false n05IkmLit,
    mk 50 true n05PrkLit, mk 54 true n05ChPrkLit, mk 57 true n05Cks1Lit, mk 58 true n05SeedLit,
    mk 60 true n05ZPrkLit, mk 64 true n05ZHmacLit, mk 65 true (n05ZHmacLit.take 8),
    mk 70 true n05APrkLit, mk 74 true n05AHmacLit, mk 75 true (n05AHmacLit.take 8) ]

@[expose] def n05ExtraCandsLit : List CandEntry :=
  n05ExtraSinglesLit ++
  (hkdf123CandsOf 51 52 53 pqxdhLabelBytes n05RkLit n05CkLit n05PqrLit ++
  (hkdf12CandsOf 55 56 whisperRatchetBytes n05ChRkLit n05ChLit ++
  (hkdf123CandsOf 61 62 63 whisperMsgKeysBytes n05ZCkLit n05ZMkLit n05ZIvLit ++
   hkdf123CandsOf 71 72 73 whisperMsgKeysBytes n05ACkLit n05AMkLit n05AIvLit)))

private theorem adFast_eq_n05 : adFast = adLit := by
  have ht : adTailFast = adTailLit := by
    unfold adTailFast peerIkFast; rw [pk5Fast_eq, sentWireInner_eq]; exact eq_of_beq (by rfl_kernel)
  unfold adFast myIkFast; rw [pk0Fast_eq, ht]; exact eq_of_beq (by rfl_kernel)

private theorem encHmacFast_eq_n05 : encHmacFast = encHmacLit := by
  unfold encHmacFast; rw [akMkFast_eq, adFast_eq_n05]; exact eq_of_beq (by rfl_kernel)

private theorem cert_n05_kdf1 :
    ((hmacSha256Fast zeroSaltBytes n05IkmLit == n05PrkLit) &&
     (hkdfBlock1Fast n05PrkLit pqxdhLabelBytes == n05RkLit) &&
     (hmacSha256Fast n05PrkLit (n05RkLit ++ (pqxdhLabelBytes ++ [2#8])) == n05CkLit) &&
     (hmacSha256Fast n05PrkLit (n05CkLit ++ (pqxdhLabelBytes ++ [3#8])) == n05PqrLit) &&
     (hmacSha256Fast n05RkLit dh4Lit == n05ChPrkLit) &&
     (hkdfBlock1Fast n05ChPrkLit whisperRatchetBytes == n05ChRkLit) &&
     (hmacSha256Fast n05ChPrkLit (n05ChRkLit ++ (whisperRatchetBytes ++ [2#8])) == n05ChLit) &&
     (hmacSha256Fast n05ChLit [0x02#8] == n05Cks1Lit) &&
     (hmacSha256Fast n05ChLit [0x01#8] == n05SeedLit) &&
     (spqrKeyBytes (spqrChainKeyFast n05PqrLit spqrA2BBytes spqrIdx1Bytes) == n05SaltLit)) = true := by
  rfl_kernel

private theorem cert_n05_kdf2 :
    ((hmacSha256Fast zeroSaltBytes n05SeedLit == n05ZPrkLit) &&
     (hkdfBlock1Fast n05ZPrkLit whisperMsgKeysBytes == n05ZCkLit) &&
     (hmacSha256Fast n05ZPrkLit (n05ZCkLit ++ (whisperMsgKeysBytes ++ [2#8])) == n05ZMkLit) &&
     (hmacSha256Fast n05ZPrkLit (n05ZMkLit ++ (whisperMsgKeysBytes ++ [3#8])) == n05ZIvLit) &&
     (hmacSha256Fast n05ZMkLit adLit == n05ZHmacLit) &&
     (hmacSha256Fast encSaltLit n05SeedLit == n05APrkLit) &&
     (hkdfBlock1Fast n05APrkLit whisperMsgKeysBytes == n05ACkLit) &&
     (hmacSha256Fast n05APrkLit (n05ACkLit ++ (whisperMsgKeysBytes ++ [2#8])) == n05AMkLit) &&
     (hmacSha256Fast n05APrkLit (n05AMkLit ++ (whisperMsgKeysBytes ++ [3#8])) == n05AIvLit) &&
     (hmacSha256Fast n05AMkLit adLit == n05AHmacLit)) = true := by
  rfl_kernel

private theorem n05_mac_disjoint_lit :
    ((computeTrMacFast zeroSaltBytes n05SeedLit ([0x05#8] ++ pk0Lit) ([0x05#8] ++ pk5Lit)
        sentWireInnerLit != encHmacLit.take 8) &&
     (computeTrMacFast n05SaltLit n05SeedLit ([0x05#8] ++ pk0Lit) ([0x05#8] ++ pk5Lit)
        sentWireInnerLit != encHmacLit.take 8)) = true := by
  unfold computeTrMacFast
  rw [whisperMessageKeysBytes, ofByteArray_toUTF8_eq "WhisperMessageKeys"]; rfl_kernel

private theorem allDagCands38_tag_le_42 :
    (allDagCands38.all fun c => decide (c.shapeTag ≤ 42)) = true := by
  rw [allDagCands38_eq]; rfl_kernel

theorem n05_nocol :
    noCandCollisionHsBool (allDagCands38 ++ n05ExtraCandsLit) allDagCands38 anchorSfxs38 = true := by
  rw [allDagCands38_eq, anchorSfxs38_eq]; rfl_kernel

private theorem mem_of_idx : ∀ {α : Type} {xs : List α} (i : Nat) {x : α},
    xs[i]? = some x → x ∈ xs
  | _, [], _, _, h => by cases h
  | _, _ :: _, 0, _, h => by injection h with h'; subst h'; exact List.mem_cons_self
  | _, _ :: _, i + 1, _, h => List.mem_cons_of_mem _ (mem_of_idx i h)

private theorem mem_allDag_single (i : Nat) {c : CandEntry}
    (h : coreSingleCands38[i]? = some c) : c ∈ allDagCands38 :=
  List.mem_append_left _ (mem_of_idx i h)

private theorem mem_extra_single (i : Nat) {c : CandEntry}
    (h : n05ExtraSinglesLit[i]? = some c) : c ∈ allDagCands38 ++ n05ExtraCandsLit :=
  List.mem_append_right _ (List.mem_append_left _ (mem_of_idx i h))

private theorem listCovers_change_shapeFn {pts : List DY.Bytes} {sf₁ sf₂ : Nat → DY.Bytes}
    {cs : List CandEntry} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (heq : ∀ c ∈ cs, c.shapeTag ≠ 0 → sf₁ c.shapeTag = sf₂ c.shapeTag)
    (h : ListCovers pts sf₁ cs xs) : ListCovers pts sf₂ cs xs := fun x hx => by
  obtain ⟨c, hc, h1, h2, h3, h4⟩ := h x hx
  exact ⟨c, hc, h1, h2, fun hnz => (h3 hnz).trans (heq c hc hnz), h4⟩

private theorem inDag_hkdf12 {interp S g pts shapeFn cs tag1 tag2 tprk infoB prkBs infoBs t1 t2}
    (hReal : RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs) (hinfo : ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1)
    (hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2)
    (hsh1 : tag1 ≠ 0 → (gamma' interp S g (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag1)
    (hsh2 : tag2 ≠ 0 → (gamma' interp S g (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag2)
    (hsub : hkdf12CandsOf tag1 tag2 infoBs t1 t2 ⊆ cs) :
    InDag interp S g pts shapeFn cs (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 := by
  have dInfo := inDag_litBytes (interp := interp) (S := S) (g := g) (pts := pts) (shapeFn := shapeFn)
    hinfo (hsub (mem_of_idx 0 rfl))
  have dT1 := inDag_kdf hReal hprk
    (inDag_concat dInfo (inDag_litBytes (by decide) (hsub (mem_of_idx 1 rfl))) rfl (hsub (mem_of_idx 3 rfl)))
    ht1 hsh1 (hsub (mem_of_idx 6 rfl))
  exact ⟨dT1, inDag_kdf hReal hprk
    (inDag_concat dT1 (inDag_concat dInfo (inDag_litBytes (by decide) (hsub (mem_of_idx 2 rfl))) rfl
      (hsub (mem_of_idx 4 rfl))) rfl (hsub (mem_of_idx 5 rfl))) hb2 hsh2 (hsub (mem_of_idx 7 rfl))⟩

private theorem inDag_hkdf123 {interp S g pts shapeFn cs tag1 tag2 tag3 tprk infoB prkBs infoBs t1 t2 t3}
    (hReal : RealPrimsMatch interp)
    (hprk : InDag interp S g pts shapeFn cs tprk prkBs) (hinfo : ofByteArray infoB = infoBs)
    (ht1 : hkdfBlock1Fast prkBs infoBs = t1)
    (hb2 : hmacSha256Fast prkBs (t1 ++ (infoBs ++ [0x02#8])) = t2)
    (hb3 : hmacSha256Fast prkBs (t2 ++ (infoBs ++ [0x03#8])) = t3)
    (hsh1 : tag1 ≠ 0 → (gamma' interp S g (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag1)
    (hsh2 : tag2 ≠ 0 → (gamma' interp S g (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag2)
    (hsh3 : tag3 ≠ 0 → (gamma' interp S g (hkdfBlock3 tprk (DY.Literal.literalToBytes infoB))).shape = shapeFn tag3)
    (hsub : hkdf123CandsOf tag1 tag2 tag3 infoBs t1 t2 t3 ⊆ cs) :
    InDag interp S g pts shapeFn cs (hkdfBlock1 tprk (DY.Literal.literalToBytes infoB)) t1 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock2 tprk (DY.Literal.literalToBytes infoB)) t2 ∧
    InDag interp S g pts shapeFn cs (hkdfBlock3 tprk (DY.Literal.literalToBytes infoB)) t3 := by
  have sub12 : hkdf12CandsOf tag1 tag2 infoBs t1 t2 ⊆ cs := fun c hc => by
    simp only [hkdf12CandsOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hsub (mem_of_idx 0 rfl), hsub (mem_of_idx 1 rfl), hsub (mem_of_idx 2 rfl),
      hsub (mem_of_idx 4 rfl), hsub (mem_of_idx 5 rfl), hsub (mem_of_idx 6 rfl),
      hsub (mem_of_idx 9 rfl), hsub (mem_of_idx 10 rfl)]
  obtain ⟨dT1, dT2⟩ := inDag_hkdf12 hReal hprk hinfo ht1 hb2 hsh1 hsh2 sub12
  exact ⟨dT1, dT2, inDag_kdf hReal hprk
    (inDag_concat dT2 (inDag_concat (inDag_litBytes hinfo (hsub (mem_of_idx 0 rfl)))
      (inDag_litBytes (by decide) (hsub (mem_of_idx 3 rfl))) rfl
      (hsub (mem_of_idx 7 rfl))) rfl (hsub (mem_of_idx 8 rfl))) hb3 hsh3 (hsub (mem_of_idx 11 rfl))⟩

private theorem len32_certs :
    hbAliceId.length = 32 ∧ hbBobId.length = 32 ∧ hbSpk.length = 32 ∧
    b0Bytes.length = 32 ∧ dhsBytes.length = 32 := by decide +kernel

/-- Shared `InDag` coverage and MAC-branch `gamma` bundle for the N05 implicit-reject key schedule
under any `RealCoins38 interp S g tr₁ tr₂ cl` and implicit-reject decap pin. -/
theorem n05_inDag_bundle {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₁ tr₂ : ExecTrace} {cl : Nat}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hPins : RealCoins38 interp S g tr₁ tr₂ cl)
    (hdecap : S.kemDecap (gamma interp S g (randTerm 16 64))
      (compKyberCt0Lit ++ [0x42#8]) = zeroSaltBytes) :
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    let pts := [randTerm tr₂.length 32]
    let sf := shapeFnN05 interp S g tr₁ tr₂ cl
    let cs := allDagCands38 ++ n05ExtraCandsLit
    (∀ c ∈ allDagCands38, c.shapeTag ≠ 0 →
      shapeFn38 interp S g tr₁ tr₂ cl c.shapeTag = sf c.shapeTag) ∧
    (∀ t ∈ [o.ek, ctN05Term tr₁, encOut tr₂ stA cl pq],
      ListCovers (pts ++ []) sf cs (gamma' interp S g t).memo) ∧
    (∀ ct : DY.Bytes,
      (∀ k iv u, u ∈ (DY.SymEnc.symDec k iv ct).toList → u = randTerm tr₂.length 32) →
      ∀ t ∈ ([o.ek, ctN05Term tr₁, encOut tr₂ stA cl pq,
          (keysN05Term tr₁).rk, (keysN05Term tr₁).ck, (keysN05Term tr₁).pqr,
          chN05Term tr₁, cks1N05Term tr₁] ++
        [DY.Spqr.zeroKey, DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)].flatMap
          (fun k =>
            let mk := trMsgKeys k (seedN05Term tr₁)
            [mk.cipherKey, mk.macKey, mk.iv,
              computeMac mk.macKey stA.myIk stA.peerIk (encWire tr₂ stA cl pq)] ++
            (DY.SymEnc.symDec mk.cipherKey mk.iv ct).toList)),
        ListCovers (pts ++ []) sf cs (gamma' interp S g t).memo) ∧
    (gamma interp S g (seedN05Term tr₁) = n05SeedLit ∧
     gamma interp S g (keysN05Term tr₁).pqr = n05PqrLit ∧
     gamma interp S g stA.myIk = [0x05#8] ++ pk0Lit ∧
     gamma interp S g stA.peerIk = [0x05#8] ++ pk5Lit ∧
     gamma interp S g (encWire tr₂ stA cl pq) = sentWireInnerLit ∧
     gamma interp S g (encMac tr₂ stA cl pq) = encHmacLit.take 8 ∧
     gamma interp S g DY.Spqr.zeroKey = zeroSaltBytes ∧
     gamma interp S g (saltN05Term tr₁) = n05SaltLit) := by
  have hCore := inDag_core38 (newPts := []) hc hReal hSpqr hPins
  let o := canonicalOut tr₁; let stA := canonicalStA tr₁; let pq := tr₂.length + 2
  let pts := [randTerm tr₂.length 32]
  let sf38 := shapeFn38 interp S g tr₁ tr₂ cl; let sf := shapeFnN05 interp S g tr₁ tr₂ cl
  let cs := allDagCands38 ++ n05ExtraCandsLit
  have hsub : allDagCands38 ⊆ cs := List.subset_append_left _ _
  have hsf_eq : ∀ c ∈ allDagCands38, c.shapeTag ≠ 0 → sf38 c.shapeTag = sf c.shapeTag := fun c hc' _ => by
    have hle : c.shapeTag ≤ 42 := of_decide_eq_true (List.all_eq_true.mp allDagCands38_tag_le_42 c hc')
    dsimp only [sf38, sf, shapeFn38, shapeFnN05, termOfTagN05]; simp [hle]
  have lift38 : ∀ {t : DY.Bytes} {bs : HwBytes},
      InDag interp S g (pts ++ []) sf38 allDagCands38 t bs →
      InDag interp S g (pts ++ []) sf cs t bs := fun h =>
    inDag_mono hsub ⟨h.1, listCovers_change_shapeFn hsf_eq h.2⟩
  obtain ⟨cR0, cR5, cR10, cR16, cREk, _, cRDhs, cRPt, _, _, cPkEk, _, cKct, _, _, _,
    cMyIk, cPeerIk, _, _, _, _, _, _, _, _, cEncSalt38, _, _, _, cEncWire, cEncMac, cEncOut, _⟩ := hCore
  have dKctLit : InDag interp S g (pts ++ []) sf cs o.ct compKyberCt0Lit := compKyberCt0_eq ▸ lift38 cKct
  have dEncSaltLit : InDag interp S g (pts ++ []) sf cs
      (DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)) encSaltLit :=
    encSaltFast_eq ▸ lift38 cEncSalt38
  have dCtN05 : InDag interp S g (pts ++ []) sf cs (ctN05Term tr₁) (compKyberCt0Lit ++ [0x42#8]) :=
    inDag_concat dKctLit (inDag_litOf (mem_extra_single 0 rfl)) rfl (mem_extra_single 1 rfl)
  obtain ⟨hl0, hl5, hl10, hlb0, hldhs⟩ := len32_certs
  have dDh1 := dh1Fast_eq ▸ inDag_agreeDhPk (tag := 17) (pkTag1 := 10) (pkTag2 := 12)
    (pk1 := pk0Fast) (pk2 := pk10Fast) (bs := dh1Fast) hc hReal (lift38 cR0) (lift38 cR10) hl0 hl10
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 16 rfl)) (hsub (mem_allDag_single 9 rfl)) (hsub (mem_allDag_single 11 rfl))
  have dDh2 := dh2Fast_eq ▸ inDag_agreeDhPk (tag := 18) (pkTag1 := 13) (pkTag2 := 11)
    (pk1 := pkEkFast) (pk2 := pk5Fast) (bs := dh2Fast) hc hReal (lift38 cREk) (lift38 cR5) hlb0 hl5
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 17 rfl)) (hsub (mem_allDag_single 12 rfl)) (hsub (mem_allDag_single 10 rfl))
  have dDh3 := dh3Fast_eq ▸ inDag_agreeDhPk (tag := 19) (pkTag1 := 13) (pkTag2 := 12)
    (pk1 := pkEkFast) (pk2 := pk10Fast) (bs := dh3Fast) hc hReal (lift38 cREk) (lift38 cR10) hlb0 hl10
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 18 rfl)) (hsub (mem_allDag_single 12 rfl)) (hsub (mem_allDag_single 11 rfl))
  have dDh4 := dh4Fast_eq ▸ inDag_agreeDhPk (tag := 20) (pkTag1 := 14) (pkTag2 := 12)
    (pk1 := pkDhsFast) (pk2 := pk10Fast) (bs := dh4Fast) hc hReal (lift38 cRDhs) (lift38 cR10) hldhs hl10
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (hsub (mem_allDag_single 19 rfl)) (hsub (mem_allDag_single 13 rfl)) (hsub (mem_allDag_single 11 rfl))
  have dRej : InDag interp S g (pts ++ []) sf cs (rejN05Term tr₁) zeroSaltBytes := by
    have hdec : S.kemDecap (gamma' interp S g (randTerm 16 64)).bytes
        (gamma' interp S g (ctN05Term tr₁)).bytes = zeroSaltBytes := by
      change S.kemDecap (gamma interp S g (randTerm 16 64)) (gamma interp S g (ctN05Term tr₁)) = _
      rw [dCtN05.1]; exact hdecap
    refine ⟨by unfold gamma rejN05Term; rw [gamma'_kemRejKey]; exact hdec, ?_⟩
    unfold rejN05Term; rw [gamma'_kemRejKey]
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_mem_cons (hsub (mem_allDag_single 25 rfl))
      ⟨hdec.symm, (by rw [assumedInjective_kemRejKey]; intro h; cases h),
       fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
      (listCovers_union (lift38 cR16).2 dCtN05.2)
  have dIkm : InDag interp S g (pts ++ []) sf cs (ikmN05Term tr₁) n05IkmLit :=
    inDag_concat (bs := n05IkmLit) (inDag_litBytes (by decide) (hsub (mem_allDag_single 20 rfl)))
      (inDag_concat (bs := n05Ikm1Lit) dDh1
        (inDag_concat (bs := n05Ikm2Lit) dDh2 (inDag_concat (bs := n05Ikm3Lit) dDh3 dRej rfl
          (mem_extra_single 2 rfl)) rfl (mem_extra_single 3 rfl)) rfl (mem_extra_single 4 rfl))
      rfl (mem_extra_single 5 rfl)
  have dZSalt : InDag interp S g (pts ++ []) sf cs zeroSalt zeroSaltBytes :=
    inDag_litBytes (by decide) (hsub (mem_allDag_single 25 rfl))
  have hk1 := cert_n05_kdf1; simp only [Bool.and_eq_true, beq_iff_eq] at hk1
  rcases hk1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨eq_n05Prk, eq_n05Rk⟩, hck⟩, hpqr⟩, eq_n05ChPrk⟩, eq_n05ChRk⟩, hch⟩,
    eq_n05Cks1⟩, eq_n05Seed⟩, eq_n05Salt⟩
  have hk2 := cert_n05_kdf2; simp only [Bool.and_eq_true, beq_iff_eq] at hk2
  rcases hk2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨eq_n05ZPrk, eq_n05ZCk⟩, hzmk⟩, hziv⟩, eq_n05ZHmac⟩, eq_n05APrk⟩,
    eq_n05ACk⟩, hamk⟩, haiv⟩, eq_n05AHmac⟩
  have dN05Prk := inDag_kdf (tag := 50) hReal dZSalt dIkm eq_n05Prk (fun _ => rfl) (mem_extra_single 6 rfl)
  obtain ⟨dN05Rk, dN05Ck, dN05Pqr⟩ := inDag_hkdf123 (tag1 := 51) (tag2 := 52) (tag3 := 53)
    (infoB := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8)
    hReal dN05Prk (ofByteArray_toUTF8_eq _) eq_n05Rk hck hpqr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ h => List.mem_append_right _ (by unfold n05ExtraCandsLit; simp only [List.mem_append]; exact .inr (.inl h)))
  have dN05ChPrk := inDag_kdf (tag := 54) hReal dN05Rk dDh4 eq_n05ChPrk (fun _ => rfl) (mem_extra_single 7 rfl)
  obtain ⟨_, dN05Ch⟩ := inDag_hkdf12 (tag1 := 55) (tag2 := 56) (infoB := "WhisperRatchet".toUTF8)
    hReal dN05ChPrk (ofByteArray_toUTF8_eq _) eq_n05ChRk hch (fun _ => rfl) (fun _ => rfl)
    (fun _ h => List.mem_append_right _ (by unfold n05ExtraCandsLit; simp only [List.mem_append]; exact .inr (.inr (.inl h))))
  have dN05Cks1 : InDag interp S g (pts ++ []) sf cs (cks1N05Term tr₁) n05Cks1Lit :=
    inDag_kdf (tag := 57) hReal dN05Ch (inDag_litBytes (by decide) (hsub (mem_allDag_single 48 rfl)))
      eq_n05Cks1 (fun _ => rfl) (mem_extra_single 8 rfl)
  have dN05Seed : InDag interp S g (pts ++ []) sf cs (seedN05Term tr₁) n05SeedLit :=
    inDag_kdf (tag := 58) hReal dN05Ch (inDag_litBytes (by decide) (hsub (mem_allDag_single 47 rfl)))
      eq_n05Seed (fun _ => rfl) (mem_extra_single 9 rfl)
  have dMyIk := lift38 cMyIk; have dPeerIk := lift38 cPeerIk; have dEncWire := lift38 cEncWire
  have dAd := adFast_eq_n05 ▸ inDag_concat (bs := adFast) dMyIk
    (inDag_concat (bs := adTailFast) dPeerIk dEncWire rfl (hsub (mem_allDag_single 39 rfl)))
    rfl (hsub (mem_allDag_single 40 rfl))
  have dN05ZPrk := inDag_kdf (tag := 60) hReal dZSalt dN05Seed eq_n05ZPrk (fun _ => rfl) (mem_extra_single 10 rfl)
  obtain ⟨dN05ZCk, dN05ZMk, dN05ZIv⟩ := inDag_hkdf123 (tag1 := 61) (tag2 := 62) (tag3 := 63)
    (infoB := "WhisperMessageKeys".toUTF8) hReal dN05ZPrk (ofByteArray_toUTF8_eq _)
    eq_n05ZCk hzmk hziv (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ h => List.mem_append_right _ (by unfold n05ExtraCandsLit; simp only [List.mem_append]; exact .inr (.inr (.inr (.inl h)))))
  have dN05ZMac := inDag_trunc8 (tag := 65)
    (inDag_kdf (tag := 64) hReal dN05ZMk dAd eq_n05ZHmac (fun _ => rfl) (mem_extra_single 11 rfl))
    rfl (fun _ => rfl) (mem_extra_single 12 rfl)
  have dN05APrk := inDag_kdf (tag := 70) hReal dEncSaltLit dN05Seed eq_n05APrk (fun _ => rfl) (mem_extra_single 13 rfl)
  obtain ⟨dN05ACk, dN05AMk, dN05AIv⟩ := inDag_hkdf123 (tag1 := 71) (tag2 := 72) (tag3 := 73)
    (infoB := "WhisperMessageKeys".toUTF8) hReal dN05APrk (ofByteArray_toUTF8_eq _)
    eq_n05ACk hamk haiv (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ h => List.mem_append_right _ (by unfold n05ExtraCandsLit; simp only [List.mem_append]; exact .inr (.inr (.inr (.inr h)))))
  have dN05AMac := inDag_trunc8 (tag := 75)
    (inDag_kdf (tag := 74) hReal dN05AMk dAd eq_n05AHmac (fun _ => rfl) (mem_extra_single 14 rfl))
    rfl (fun _ => rfl) (mem_extra_single 15 rfl)
  have hpqr_eq : gamma interp S g (keysN05Term tr₁).pqr = n05PqrLit := dN05Pqr.1
  have hγ_salt : gamma interp S g (saltN05Term tr₁) = n05SaltLit := by
    unfold saltN05Term
    rw [gamma_spqrChainKey_real interp g hSpqr, hpqr_eq,
        show gamma interp S g spqrA2B = spqrA2BBytes by
          unfold spqrA2B DY.Spqr.encodeSpqrDirectionParams; rw [gamma_literalToBytes_eq]; decide +kernel,
        show gamma interp S g (DY.Spqr.spqrIdx 1) = spqrIdx1Bytes by
          unfold DY.Spqr.spqrIdx DY.Spqr.encodeSpqrIndexTerm; rw [gamma_literalToBytes_eq]; decide +kernel]
    exact eq_n05Salt
  have dPkEk := lift38 cPkEk; have dEncOut := lift38 cEncOut; have dRPt := lift38 cRPt
  refine ⟨hsf_eq, fun t ht => ?_, fun ct hct t ht => ?_, dN05Seed.1, dN05Pqr.1,
    by rw [dMyIk.1, myIkFast, pk0Fast_eq], by rw [dPeerIk.1, peerIkFast, pk5Fast_eq],
    by rw [dEncWire.1, sentWireInner_eq], by rw [(lift38 cEncMac).1, encMacFast, encHmacFast_eq_n05],
    dZSalt.1, hγ_salt⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl; exacts [dPkEk.2, dCtN05.2, dEncOut.2]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_append, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
    exacts [dPkEk.2, dCtN05.2, dEncOut.2, dN05Rk.2, dN05Ck.2, dN05Pqr.2, dN05Ch.2, dN05Cks1.2,
      dN05ZCk.2, dN05ZMk.2, dN05ZIv.2, dN05ZMac.2, by rw [hct _ _ _ hdec0]; exact dRPt.2,
      dN05ACk.2, dN05AMk.2, dN05AIv.2, dN05AMac.2, by rw [hct _ _ _ hdec1]; exact dRPt.2]

theorem n05_mac_ne_of_gammas {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {k seed myIk peerIk wire mac : DY.Bytes}
    (hseed : gamma interp S g seed = n05SeedLit)
    (hmyIk : gamma interp S g myIk = [0x05#8] ++ pk0Lit)
    (hpeerIk : gamma interp S g peerIk = [0x05#8] ++ pk5Lit)
    (hwire : gamma interp S g wire = sentWireInnerLit)
    (hmac : gamma interp S g mac = encHmacLit.take 8)
    (hk : gamma interp S g k = zeroSaltBytes ∨ gamma interp S g k = n05SaltLit) :
    gamma interp S g (computeMac (trMsgKeys k seed).macKey myIk peerIk wire) ≠
      gamma interp S g mac := by
  have hmd := n05_mac_disjoint_lit; simp only [Bool.and_eq_true, bne_iff_ne] at hmd
  rw [gamma_computeMac_trMsgKeys_real S g hReal, hseed, hmyIk, hpeerIk, hwire, hmac]
  rcases hk with hk | hk <;> rw [hk]; exacts [hmd.1, hmd.2]

/-! ## 2. `pN05`, `xN05`, `bobTrials`, and `not_nextEventCollides_ev2_n05_real` -/

private def lit_ikAPk : HwBytes := fast_hex "5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c"
private def lit_ekPk : HwBytes := fast_hex "abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d"
private def lit_mac1 : HwBytes := fast_hex "e92926fbc7cfaa39"

private theorem eq_ikAPub_lit : ikAPub_23209 = lit_ikAPk := eq_of_beq (by rfl_kernel)
private theorem eq_ekAPub_lit : ekAPub_23209 = lit_ekPk := eq_of_beq (by rfl_kernel)
private theorem eq_mac1_lit : mac1_23209 = lit_mac1 := eq_of_beq (by rfl_kernel)

private theorem msg38N05Fast_parses : (parsePreKeyWire msg38N05Fast).isSome = true := by rfl_kernel
private def pN05 : PreKeyFields := (parsePreKeyWire msg38N05Fast).get msg38N05Fast_parses
private theorem parse_msg38N05Fast : parsePreKeyWire msg38N05Fast = some pN05 :=
  (Option.some_get msg38N05Fast_parses).symm
private theorem parse_msg38_n05 : parsePreKeyWire msg38_n05 = some pN05 :=
  msg38_n05_eq_fast ▸ parse_msg38N05Fast

private def pN05MatchesSentBool : Bool :=
  match parsePreKeyWire msg38N05Fast, parsePreKeyWire sentWireFast with
  | some p, some q =>
    (msg38N05Fast.head? == some wirePrekeyTag) && (p.version == q.version) &&
    (p.preKeyId == q.preKeyId) && (p.signedPreKeyId == q.signedPreKeyId) &&
    (p.kyberPreKeyId == q.kyberPreKeyId) && (p.identityKey == q.identityKey) &&
    (p.baseKey == q.baseKey) &&
    (p.kyberCiphertext == some (kyberKey (compKyberCt0 ++ [0x42#8]))) &&
    (p.message == q.message) && (p.inner.ciphertext == q.inner.ciphertext) &&
    (p.inner.senderRatchetKey.bytes.toList == q.inner.senderRatchetKey.bytes.toList) &&
    (p.inner.pqRatchet == q.inner.pqRatchet) && (p.inner.counter == q.inner.counter) &&
    (preKeySpqrIndex p == 1)
  | _, _ => false

private theorem cert_pN05_matches_sent : pN05MatchesSentBool = true := by rfl_kernel

private theorem cert_ecKey_aux_lit :
    (0x05#8 :: lit_ikAPk == ecKey lit_ikAPk) && (0x05#8 :: lit_ekPk == ecKey lit_ekPk) &&
    ((0x05#8 :: lit_ekPk).take 33 == ecKey lit_ekPk) &&
    ((0x05#8 :: lit_ikAPk).take 33 == ecKey lit_ikAPk) && (lit_mac1.length == 8) = true := by
  rfl_kernel

private theorem cert_pN05_props :
    msg38N05Fast.head? = some wirePrekeyTag ∧ pN05.version = 4 ∧ pN05.preKeyId = none ∧
    pN05.signedPreKeyId = hbSetup.spkId ∧ pN05.kyberPreKeyId = some hbSetup.kpkId ∧
    pN05.identityKey = ecKey ikAPub_23209 ∧ pN05.baseKey = ecKey ekAPub_23209 ∧
    pN05.kyberCiphertext = some (kyberKey (compKyberCt0 ++ [0x42#8])) ∧
    pN05.message = wire1_23209 ++ mac1_23209 ∧ pN05.inner.ciphertext = ct0_23209 ∧
    pN05.inner.senderRatchetKey.bytes.toList = dhsAPub_23209 ∧
    pN05.inner.pqRatchet = pqMsg1_23209 ∧ pN05.inner.counter = 0#32 ∧ preKeySpqrIndex pN05 = 1 ∧
    (0x05#8 :: ekAPub_23209).take 33 = ecKey ekAPub_23209 ∧
    (0x05#8 :: ikAPub_23209).take 33 = ecKey ikAPub_23209 ∧ mac1_23209.length = 8 := by
  have hm := cert_pN05_matches_sent
  unfold pN05MatchesSentBool at hm; rw [parse_msg38N05Fast, parse_sentWireFast] at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhd, hver⟩, hopk⟩, hspk⟩, hkpk⟩, hik⟩, hbk⟩, hkyb⟩, hmsg⟩, hct⟩, hsrk⟩, hpq⟩, hcnt⟩, hidx⟩
  obtain ⟨qs_ver, qs_opk, qs_spk, qs_kpk, _, qs_ik, qs_bk, qs_srk, qs_cnt, _,
    qs_ct, qs_pq, qs_msg, _⟩ := cert_pSent23209_props
  have haux := cert_ecKey_aux_lit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at haux
  rcases haux with ⟨⟨⟨⟨hik_ec, hek_ec⟩, htake_ek⟩, htake_ik⟩, hm8⟩
  exact ⟨hhd, hver.trans qs_ver, hopk.trans qs_opk, hspk.trans qs_spk, hkpk.trans qs_kpk,
    by rw [hik, qs_ik, eq_ikAPub_lit]; exact hik_ec, by rw [hbk, qs_bk, eq_ekAPub_lit]; exact hek_ec,
    hkyb, hmsg.trans qs_msg, hct.trans qs_ct, hsrk.trans qs_srk, hpq.trans qs_pq,
    hcnt.trans qs_cnt, hidx, eq_ekAPub_lit ▸ htake_ek, eq_ikAPub_lit ▸ htake_ik, eq_mac1_lit ▸ hm8⟩

private theorem canonicalOut_t4_eq : canonicalOut t4 = o1Pure := by
  unfold canonicalOut Common443.CompPrefixInvAlice.iniAliceOut o1Pure; rw [t4_length]; rfl
private theorem canonicalStA_t4_eq : canonicalStA t4 = stA0Pure := by
  unfold canonicalStA Common443.CompPrefixInvAlice.iniAliceStartState stA0Pure aliceSt
  rw [canonicalOut_t4_eq, t4_length]; rfl
private theorem encSt_t5_eq : encSt t5 (canonicalStA t4) 64 = stA1Pure 64 := by
  rw [canonicalStA_t4_eq]; unfold encSt stA1Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt
  rw [t5_length]; rfl
private theorem encSalt_t5_eq_key0 : encSalt t5 stA0Pure 64 (t5.length + 2) = key0Pure := by
  rw [encSalt_self, t5_length]; exact spqrSend_spqrInit_key_eq ..
private theorem encWire_t5_eq : encWire t5 stA0Pure 64 (t5.length + 2) = (encSig1Pure 64).2.wire := by
  unfold encWire encSig1Pure encSig; rw [encSalt_t5_eq_key0, t5_length]; rfl
private theorem encMac_t5_eq : encMac t5 stA0Pure 64 (t5.length + 2) = (encSig1Pure 64).2.mac := by
  unfold encMac; rw [encWire_t5_eq, encSalt_t5_eq_key0]; rfl
private theorem encOut_t5_eq : encOut t5 (canonicalStA t4) 64 (t5.length + 2) = encMsg1Pure 64 := by
  rw [canonicalStA_t4_eq]; unfold encOut; rw [encWire_t5_eq, encMac_t5_eq]; rfl

private def xN05 : PreKeyRep :=
  ⟨(canonicalOut t4).ek, ctN05Term t4, encOut t5 (canonicalStA t4) 64 (t5.length + 2)⟩

private theorem xN05_mem_23209_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S) (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    xN05 ∈ preKeyRepresentationsOn interp r S gClean23209 (t6Clean 64) msg38_n05 := by
  have hc := hf.1.2.1; have hReal := hf.1.2.2
  obtain ⟨_, _, _, hek0, hpk24, _⟩ := gamma_gClean23209_pks S hReal
  obtain ⟨hct0, _, _, _⟩ := gamma_gClean23209_o1 hc hReal hkpk
  obtain ⟨_, _, hpqMsg1, _, _, _, _, hct1, hwire1, hmac1, henc1⟩ :=
    gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  obtain ⟨_, hp_ver, hp_opk, hp_spkId, hp_kpkId, hp_ikA, hp_bk, hp_kybCt, hp_msg, hp_ct,
    hp_srk, hp_pq, hp_cnt, _, htake_ek, htake_ik, hm8⟩ := cert_pN05_props
  have hle56 : t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
  have hkct : (ctN05Term t4).AttackerKnows (t6Clean 64) := by
    unfold ctN05Term; rw [canonicalOut_t4_eq]
    exact DY.Concat.attacker_knows_concat o1Pure.ct (litOf [0x42#8]) (t6Clean 64)
      (getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 t5_sent_25_26.2))
      (DY.Literal.attacker_knows_literalToBytes ⟨([0x42#8].map UInt8.ofBitVec).toArray⟩ _)
  have hkmsg : (encMsg1Pure 64).AttackerKnows (t6Clean 64) := by
    have hls := lastSent_t5_t6Clean 64; unfold lastSent at hls; split at hls
    · exact getMessageSentAt_attackerKnows hls
    · cases hls
  dsimp only [xN05]; rw [canonicalOut_t4_eq, encOut_t5_eq]
  refine ⟨getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 t5_sent_25_26.1), hkct, hkmsg,
    ⟨pN05, parse_msg38_n05, by rw [hek0, hp_bk]; exact htake_ek,
      by unfold ctN05Term; rw [canonicalOut_t4_eq, gamma_concat, hct0, gamma_litOf_eq, hp_kybCt],
      by rw [henc1, hp_msg], hp_ver, by rw [hf.1.1.2.2.2.2.1, hp_spkId],
      by rw [hf.1.1.2.2.2.2.2.1, hp_kpkId],
      by unfold ProtocolSetup.ikASecBytes; rw [hf.1.1.2.2.2.2.2.2.1, pubBytes_aliceId_23209 hReal, hp_ikA]; exact htake_ik,
      ⟨false, pN05, parse_msg38_n05, hp_opk⟩⟩,
    ⟨pN05, parse_msg38_n05, ⟨(encSig1Pure 64).2, parse_encMsg _ _ _ _,
      by rw [hwire1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.take_left],
      by rw [hmac1, hp_msg, List.length_append, hm8, Nat.add_sub_cancel, List.drop_left],
      spqrHeaded_computeMac _ _ _ _, by rw [hct1, hp_ct],
      by dsimp only [encSig1Pure, encSig, stA0Pure, aliceSt]; rw [hpk24, hp_srk],
      by change gamma interp S gClean23209 (pqMsg1Pure 64) = _; rw [hpqMsg1, hp_pq],
      by change (0 : UInt32).toNat = pN05.inner.counter.toNat; rw [hp_cnt]; rfl,
      by change (4 : UInt8).toNat = pN05.version; rw [hp_ver]; rfl⟩⟩⟩

private theorem bobTrials_n05_t6Clean {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    bobTrials r (t6Clean 64) pN05 xN05 (encSig1Pure 64).2 = [] ∨
    ∃ own : List DY.Bytes,
      (∀ k ∈ own, k ∈ ([DY.Spqr.zeroKey, saltN05Term t4] : List DY.Bytes)) ∧
      bobTrials r (t6Clean 64) pN05 xN05 (encSig1Pure 64).2 =
        [{ peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk
           extra := [(keysN05Term t4).rk, (keysN05Term t4).ck, (keysN05Term t4).pqr,
             chN05Term t4, cks1N05Term t4]
           ownSalts := own, seed? := some (seedN05Term t4) }] := by
  unfold bobTrials ProtocolSetup.ikAPubTerm ProtocolSetup.ikBPubTerm ProtocolSetup.ikBSecTerm
    ProtocolSetup.spkSecTerm ProtocolSetup.pqskSecTerm
  rw [cert_pN05_props.2.2.1, cert_pN05_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      setupSecret_eq_r0 ha hb hopk 1, setupSecret_eq_r0 ha hb hopk 2,
      setupSecret_eq_r0 ha hb hopk 4, setupPublic_eq_r0 ha hb hopk 0,
      setupPublic_eq_r0 ha hb hopk 2]
  dsimp only; split
  · exact Or.inl rfl
  · right
    have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq r0 (by show "alice" ≠ "bob"; decide)
    rw [setupPublic_0_bridge _ (by show "alice" ≠ "bob"; decide),
        setupPublic_2_bridge _ (by show "alice" ≠ "bob"; decide),
        show setupSecret r0 1 = tRnd 5 32 by unfold setupSecret; rw [hsr]; rfl,
        show setupSecret r0 2 = tRnd 10 32 by unfold setupSecret; rw [hsr]; rfl,
        show setupSecret r0 4 = tRnd 16 64 by unfold setupSecret; rw [hsr]; rfl,
        show xN05.ct = ctN05Term t4 from rfl,
        show xN05.ek = dhPk (randTerm t4.length 32) by dsimp only [xN05]; rw [canonicalOut_t4_eq, t4_length]; rfl,
        show tRnd 16 64 = randTerm 16 64 from rfl, errToOption_kemDecap_ctN05, Option.getD_none]
    have hkeys : pqxdhKdf (pqxdhIkm (agree (dhPk (randTerm 0 32)) (tRnd 10 32))
        (agree (dhPk (randTerm t4.length 32)) (tRnd 5 32))
        (agree (dhPk (randTerm t4.length 32)) (tRnd 10 32))
        (Option.map (fun x => agree (dhPk (randTerm t4.length 32)) x) none)
        (DY.PQKem.kemRejKey (randTerm 16 64) (ctN05Term t4))) = keysN05Term t4 := by
      unfold keysN05Term ikmN05Term rejN05Term
      rw [agree_comm (randTerm 0 32) (tRnd 10 32), agree_comm (randTerm t4.length 32) (tRnd 5 32),
          agree_comm (randTerm t4.length 32) (tRnd 10 32)]; rfl
    have hc : (createChain (keysN05Term t4).rk (encSig1Pure 64).2.ratchetKey (tRnd 10 32)).2 =
        chN05Term t4 := by
      unfold chN05Term tRnd; rw [t4_length]
      change (createChain (keysN05Term t4).rk (dhPk (randTerm 24 32)) (randTerm 10 32)).2 = _
      rw [createChain_comm]
    rw [hkeys, hc, show (encSig1Pure 64).2.counter = 0 from rfl]
    dsimp only [consumeMessageKey, skippedSeeds, List.append_nil]
    refine ⟨_, fun k hk => ?_, rfl⟩
    rcases hrec : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (keysN05Term t4).pqr spqrB2A)
        (encSig1Pure 64).2.pqRatchet 1 with _ | ⟨_, ownK⟩ <;> rw [hrec] at hk
    · cases hk
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hk; subst hk
      have hown := spqrRecv_spqrInit_spqrB2A_eq_bridge hrec
      simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte] at hown
      rw [hown]; exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem realCoins38_gClean23209 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    RealCoins38 interp S gClean23209 t4 t5 64 := by
  obtain ⟨hr0, hr5, hr10, hr16, hr22, hr23, hr24, hr31, hr32, _⟩ := gamma_gClean23209_rands interp S
  obtain ⟨_, _, _, _, _, _, _, _, hwire1, _, _⟩ := gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  exact ⟨by decide, hr0, hr5, hr10, hr16.trans (by rfl_kernel),
    by rw [t4_length]; exact hr22.trans (by rfl_kernel), by rw [t4_length]; exact hr23,
    by rw [t4_length]; exact hr24.trans (by rfl_kernel),
    by rw [t5_length]; exact hr31.trans (by rfl_kernel),
    by rw [t5_length]; exact hr32.trans (by rfl_kernel),
    by unfold gamma at hr16 ⊢; rw [gamma'_kemPk]; exact (congrArg S.kemPk hr16).trans hkpk,
    by rw [canonicalStA_t4_eq, encWire_t5_eq]
       exact hwire1.trans (by rw [sentWireInner_eq]; exact eq_of_beq (by rfl_kernel))⟩

private theorem not_bobStartCollides_n05_23209_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedN05 setup (interp, W) r)
    (hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hgs : GhostAndSemMatchSetup interp r S gClean23209)
    (hSpqr : RealSpqrSemantics S) (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S gClean23209
        (runTrace r (ssClean2 64)) (visClean2 64) (honestSaltsOf r (ssClean2 64)) pN05 xN05 := by
  have hc := hf_hb.1.2.1; have hReal := hf_hb.1.2.2
  have ha := hf_hb.2.2.1; have hb := hf_hb.2.2.2; have hopk := hf_hb.1.1.2.1
  have hPins := realCoins38_gClean23209 hc hReal hSpqr hkpk
  have hdecap : S.kemDecap (gamma interp S gClean23209 (randTerm 16 64))
      (compKyberCt0Lit ++ [0x42#8]) = zeroSaltBytes := by
    obtain ⟨_, _, _, hr16, _, _, _, _, _, _⟩ := gamma_gClean23209_rands interp S
    rw [show randTerm 16 64 = tRnd 16 64 from rfl, hr16, ← hf_hb.2.1.2.1, ← compKyberCt0_eq, hgs.2.2]
    unfold kyberDecapsBytes
    have hdec : interp kyberDecapsSymbol [r.kyberSecB.drop 1, compKyberCt0 ++ [0x42#8]] =
        some n05DefaultRejKey := hf.2 _ _ (by rw [List.length_append, compKyberCt0_length]; decide)
    rw [hdec, Option.getD_some]; rfl
  obtain ⟨hsf_eq, hCov_base, hCov_trial, hγ_seed, _, hγ_myIk, hγ_peerIk, hγ_wire, hγ_mac,
    hγ_zero, hγ_salt⟩ := n05_inDag_bundle hc hReal hSpqr hPins hdecap
  let pts : List DY.Bytes := [randTerm t5.length 32]
  let sf := shapeFnN05 interp S gClean23209 t4 t5 64
  let cs := allDagCands38 ++ n05ExtraCandsLit
  have hProxyCov : ListCovers (pts ++ []) sf allDagCands38
      (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64] ++
        ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] :
          List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
        pqSecrets7003 ++ [randTerm 31 32]).flatMap fun t => (gamma' interp S gClean23209 t).memo) := by
    have hPR := listCovers_change_shapeFn hsf_eq (listCovers_proxyRoots38 (newPts := []) hc hReal hSpqr hPins)
    refine listCovers_flatMap_of_forall fun t ht x hx => hPR x (List.mem_flatMap.mpr ⟨t, ?_, hx⟩)
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (((rfl | rfl | rfl) | ⟨ls, hls, htp⟩) | hsec) | rfl
    · rw [← canonicalOut_t4_eq]; dsimp only [proxyRoots38]; simp
    · rw [← canonicalOut_t4_eq]; dsimp only [proxyRoots38]; simp
    · rw [← encOut_t5_eq]; dsimp only [proxyRoots38]; simp
    · exact trStateProxyRoots_sub_proxyRoots38 t4 t5 64 (ls := ls)
        (by rw [encSt_t5_eq, canonicalStA_t4_eq]; simpa using hls) t htp
    · simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at hsec
      rcases hsec with rfl | rfl | rfl | rfl <;> (dsimp only [proxyRoots38, tRnd, randTerm]; simp)
    · dsimp only [proxyRoots38]; rw [t5_length]; simp
  have hNoMemo : ∀ (newTerms : List DY.Bytes),
      (∀ t ∈ newTerms, ListCovers (pts ++ []) sf cs (gamma' interp S gClean23209 t).memo) →
      ¬ DY.Libsignal.Composed.Refinement.MemoCollisionOn interp r S gClean23209
          (fun u => u.AttackerKnows (t6Clean 64)) (t6Clean 64) (visClean2 64) newTerms [] :=
    fun _ hNew => not_memoCollisionOn_of_candHsBool
      (storedStates_t6Clean ha hb hopk 64) (sendTerms_visClean2 64) (storedSecrets_t6Clean 64)
      (by rw [plaintextTerms_visClean2]; dsimp only [pts]; rw [t5_length]; rfl)
      (listCovers_flatMap_of_forall hNew) (by simpa [pts, t5_length] using hProxyCov)
      (fun ls hls => anchors_mem_anchorSfxs38 hc hReal hSpqr hPins ls (by rw [encSt_t5_eq, canonicalStA_t4_eq]; exact hls))
      n05_nocol
  have hWireEq : (encSig1Pure 64).2.wire = encWire t5 (canonicalStA t4) 64 (t5.length + 2) := by
    rw [canonicalStA_t4_eq, encWire_t5_eq]
  have hMacEq : (encSig1Pure 64).2.mac = encMac t5 (canonicalStA t4) 64 (t5.length + 2) := by
    rw [canonicalStA_t4_eq, encMac_t5_eq]
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  rw [show parseTrSignalMsg xN05.msg = some (encSig1Pure 64).2 by
        dsimp only [xN05]; rw [encOut_t5_eq]; exact parse_encMsg stA0Pure (tRnd 32 64) _ (tRnd 31 32),
      runTrace_ssClean2 ha hb hopk, honestSaltsOf_ssClean2 ha hb hopk]
  dsimp only; rintro (hkm | hmemo | hmac)
  · exact not_kyberMismatchOn_of_view_none (ctN05_view_encap_none t4) hkm
  · rcases bobTrials_n05_t6Clean ha hb hopk with hnil | ⟨own, _, hsingleton⟩
    · rw [hnil, List.flatMap_nil, List.append_nil] at hmemo; exact hNoMemo _ hCov_base hmemo
    · rw [hsingleton] at hmemo
      refine hNoMemo _ (fun t ht => ?_) hmemo
      simp only [xN05, trialTerms, key0Pure, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append] at ht
      rw [← canonicalOut_t4_eq, ← canonicalStA_t4_eq, hWireEq] at ht
      exact hCov_trial (encSig1Pure 64).2.ciphertext
        (fun _ _ _ h => (symDec_symEnc_mem_eq h).trans (by rw [t5_length]; rfl)) t
        (by simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append] using ht)
  · rcases bobTrials_n05_t6Clean ha hb hopk with hnil | ⟨own, hown_sub, hsingleton⟩
    · rw [hnil] at hmac; exact not_macTagForgeryOrCollision_nil hmac
    · rw [hsingleton] at hmac
      refine not_macTagForgeryOrCollision_of_ne (fun ctx hctx seed hseed k hk => ?_) hmac
      rcases List.mem_singleton.mp hctx with rfl
      injection hseed with hseed'; subst hseed'; dsimp only
      rw [← canonicalStA_t4_eq, hWireEq, hMacEq]
      refine n05_mac_ne_of_gammas hReal hγ_seed hγ_myIk hγ_peerIk hγ_wire hγ_mac ?_
      have hk_cases := hown_sub k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_cases
      rcases hk_cases with rfl | rfl; exacts [Or.inl hγ_zero, Or.inr hγ_salt]

/-- Refutes `NextEventCollides` at Call 2 (`evRecv msg38_n05`) after the clean 2-call prefix
`[.run evInit, .run evSend]` under `CliSetupMatchesRealPinnedN05 setup` and `RealSpqrSemantics S`. -/
theorem not_nextEventCollides_ev2_n05_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinnedN05 setup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hex : Explains interp r S g ss vis [.run evInit, .run evSend]) :
    ¬ NextEventCollides interp r S g ss vis [.run evInit, .run evSend] (evRecv msg38_n05) := by
  have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r :=
    ⟨⟨hf.1.1.1, hf.1.1.2.1, hf.1.1.2.2⟩, hf.1.2.1, hf.1.2.2⟩
  obtain ⟨hgs, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf_hb hex.1
  obtain ⟨body, hcons⟩ : ∃ body, msg38N05Fast = wirePrekeyTag :: body :=
    ⟨_, eq_cons_tail_of_head? cert_pN05_props.1⟩
  have hin : (evRecv msg38_n05).input = wirePrekeyTag :: body := msg38_n05_eq_fast.trans hcons
  exact not_nextEventCollides_accepted_prekey rfl hin
    (by rw [← hcons, ← msg38_n05_eq_fast]; exact parse_msg38_n05)
    (not_knownBaseKeyOn_of_no_recv hf_hb.1.1.1 hex rfl)
    (not_preKeyStartCollidesOrRejects_of_clean (explains_clean2_23209_real hf_hb hSpqr hex.1)
      not_readCollisionCli_ssClean2_23209_real
      (by rw [← hcons, ← msg38_n05_eq_fast, runTrace_ssClean2 hf_hb.2.2.1 hf_hb.2.2.2 hf_hb.1.1.2.1]
          exact xN05_mem_23209_real hf_hb hSpqr hkpk)
      (not_bobStartCollides_n05_23209_real hf hf_hb hgs hSpqr hkpk))

end Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Memo
