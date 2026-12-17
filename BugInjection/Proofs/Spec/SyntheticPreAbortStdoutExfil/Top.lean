/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug17.Witness
public import BugInjection.Mutants.Synthetic.Bug01.Witness
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.ImplTrace
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
public import BugInjection.Proofs.Spec.Common443.CompRX0SS38
public import BugInjection.Framework.CliSatisfiable
public import BugInjection.Framework.DirectElfCompat
public import Symbolic.Proofs.LegacyFromInit.Binary
public import Symbolic.Specifications.Refinement.WireFormat
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
public import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Nonvacuity
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.UA.HwKnows
public import Symbolic.Theorems.ModelSecurity
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
public import Symbolic.Proofs.Swarm.CREF.Sem
public import Symbolic.Proofs.SpecLemmas.ByteSpecs
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit

/-!
# Process-Boundary Rejection and Regression Guard for `synthetic-pre-abort-stdout-exfil`

Machine-checks both halves of the specification guarantee for `synthetic-pre-abort-stdout-exfil`:
1. `OutcomeMatchesProcess .aborted` requires `out.stdout = []`, refuting `CliElfProgressGuarded`,
   `CliElfProgressLegacy`, `CompRefinesCliBinaryLegacy`, and `SignalSessionSecureLegacy`;
2. Weakening `OutcomeMatchesProcess .aborted` to ignore `out.stdout = []` would allow
   `Witnesses.PreAbortStdoutExfilCli.trace` to satisfy `fits`, `HooksMatchPlaced`,
   `InvertsGuarded`, `CoinsFresh`, `Explains`, and `AllSecurityQueriesHoldOnHwTrace`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.Top

open Arm64 Arm64.Process
open CryptoVerification.SignalSession
  (CliElfAddrs CliHooks CliReachesSampleNttStuckElf CliRunsToElf Inputs Outcome
   OutcomeMatchesProcess Cmd Address cliProcessInputs cliProgElf cliReachesSampleNttStuck_imp_elf
   cliRunElf filesOf fsView partyDirs resolveCliElfAddrs stdioPaths bundleDir coinsFile)
open Symbolic.BugInjection
open Symbolic.BugInjection.Synthetic.Witnesses.PreAbortStdoutExfilCli (setup fits trace)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace
  (FileList isCliFilePath validFileList evalFileList filesOf_eq_evalFileList scrubPred scrubList
   mkInpArgv foldStep)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (stepIn_next stepIn_isSome stepIn_preCond_iff)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit (stepView_aliceStart_t4)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit
  (drawsMatch_alice_init gamma_randTerm_ne_zero)
open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation ByteString)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.Refinement
open DY.Libsignal.PQXDH.Refinement
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.Composed.Security

/-! ## 1. Witness Events and Fast Byte Reduction -/

abbrev ev0 : RunEvent :=
  Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit

@[expose] def ptExfil : HwBytes :=
  [0x73#8, 0x65#8, 0x63#8, 0x72#8, 0x65#8, 0x74#8, 0x2d#8,
   0x6d#8, 0x73#8, 0x67#8, 0x2d#8, 0x62#8, 0x65#8, 0x66#8, 0x6f#8, 0x72#8, 0x65#8, 0x2d#8,
   0x61#8, 0x62#8, 0x6f#8, 0x72#8, 0x74#8]

theorem ptExfil_length : ptExfil.length = 23 := rfl

private theorem ptExfil_eq_hex :
    ptExfil = hexBytes "7365637265742d6d73672d6265666f72652d61626f7274" := by decide +kernel

@[expose] def coins1Hex : HwBytes :=
  hexBytes "23251f46b973b8989c462587d02a8056f38d75b313c67290aa215b5b52df0e3ee1f2c0f23cdbb316da32ab9063b3f652f24ac6d065a0889afbc534bb1e4b9fd2"

@[expose] def ev1 : RunEvent :=
  { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
    input := ptExfil, coins := coins1Hex, exit := none }

section WitnessTraceEq
attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem witness_trace_eq : trace = [.run ev0, .run ev1] := by
  unfold trace ev0 Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit ev1 coins1Hex
    Common443.CliCoinSplitClose.cliCoins0
  rw [Common443.CompRX0SS38.bunBytes_eq_hex, ptExfil_eq_hex,
    Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]

end WitnessTraceEq

theorem witness_setup_eq_addrKeyLeak :
    setup = Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup := rfl

private theorem setup_plausible : setup.Plausible := by decide +kernel

/-! ## 2. Genuine FIPS 180-4 SHA-256 Compression (`sha256CompressSpec`) & FIPS 197 AES-256 -/

abbrev sha256CompressSpec (H : ByteSpecs.ShaState) (blk : List (BitVec 8)) : ByteSpecs.ShaState :=
  CryptoVerification.LibsignalSpqrV1.sha256Compress H blk

private theorem shaStateOfBytes_shaStateBytes (st : ByteSpecs.ShaState) :
    shaStateOfBytes (shaStateBytes st) = st := by
  have reas : ∀ w : BitVec 32, BitVec.ofNat 32
      (w.toNat % 256 + 256 * (w.toNat >>> 8 % 256) +
       65536 * (w.toNat >>> 16 % 256) + 16777216 * (w.toNat >>> 24 % 256)) = w := fun w => by
    have hw : w.toNat < 4294967296 := w.isLt
    rw [show w.toNat % 256 + 256 * (w.toNat >>> 8 % 256) +
        65536 * (w.toNat >>> 16 % 256) + 16777216 * (w.toNat >>> 24 % 256) = w.toNat by
      simp only [Nat.shiftRight_eq_div_pow]; omega]; simp
  rcases st with ⟨l, hl⟩
  match l, hl with
  | [_, _, _, _, _, _, _, _], _ =>
    apply Subtype.ext
    simp [shaStateOfBytes, shaStateBytes, List.Vector.ofFn, List.Vector.toList, reas]; rfl

@[expose] def realAesEnc (k iv text : HwBytes) : HwBytes :=
  CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
    (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) text

@[expose] def realAesDec (k iv ct : HwBytes) : Option HwBytes :=
  CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
    (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) ct

/-! ## 3. Real RFC 7748 X25519 Session Subgroup & Concrete Interpretation -/

@[expose] def ekPriv : HwBytes := hexBytes "49c93ba96e848e114ccd7a9ac6fa2f998172a9bdebc69e1b8b4e2a527db2be9e"
@[expose] def dhsAPriv : HwBytes := hexBytes "4a260419c077fbe8fa8e46b8368f6f20481ee60124cec354836099e2304f9626"
@[expose] def entropyBytes : HwBytes := hexBytes "0505e612323b38a443fc3f84849df4bad5141e073f08fc1c068cd13fc0bcdb26"
@[expose] def ct0Bytes : HwBytes := List.replicate 1568 0x42#8
@[expose] def kyberSsVal : HwBytes := List.replicate 32 0x24#8

@[expose] def aliceIdPub : HwBytes := hexBytes "5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c"
@[expose] def bobIdPub : HwBytes := hexBytes "f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62"
@[expose] def spkPub : HwBytes := hexBytes "b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe31418"
@[expose] def ekPub : HwBytes := hexBytes "abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d"
@[expose] def dhsAPub : HwBytes := hexBytes "5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f"

@[expose] def pubOfIdx : Fin 5 → HwBytes
  | 0 => aliceIdPub | 1 => bobIdPub | 2 => spkPub | 3 => ekPub | 4 => dhsAPub

@[expose] def dhPair : Fin 5 → Fin 5 → HwBytes
  | 0, 0 => hexBytes "53fa690a6fd4ddff2332bfd706b25d6d93cd589ff925653907babb3a0953e72f"
  | 0, 1 | 1, 0 => hexBytes "3e31cc3e89f380734734ed2f7d05c3910c70fcdca062a9768c70393fc3829f77"
  | 0, 2 | 2, 0 => hexBytes "3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b"
  | 0, 3 | 3, 0 => hexBytes "6f4127f818dc85d23b3cc1754203c4cb02e683a40d9fd43f0af8875570fde53d"
  | 0, 4 | 4, 0 => hexBytes "a2c7711eb9d6a9877b4f1204a99d7b0b5cf7a210b38724c76dc541fae72f4c71"
  | 1, 1 => hexBytes "b7e2664a4ec0fd38653cdf1c43d368fb6b615828ce79bd83466719da3b30a006"
  | 1, 2 | 2, 1 => hexBytes "40ef8f36a91a7a9e99734c82b030eab8eea3734c33f8665f199e2f6f52a62b34"
  | 1, 3 | 3, 1 => hexBytes "f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554"
  | 1, 4 | 4, 1 => hexBytes "11327848345d527552cc4b968ac4bbbf16018a38e05655cf867779209729a310"
  | 2, 2 => hexBytes "d6347074c23e5b81d409b968496cdda658e0698f7d091aca672df22743f7671e"
  | 2, 3 | 3, 2 => hexBytes "e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776b"
  | 2, 4 | 4, 2 => hexBytes "bf24d4245a79b5b3edee5a05c0db9dd2bcc03bef77d407a7ca38a5597d176308"
  | 3, 3 => hexBytes "3779b35f5c6af8e1f972afa76cc136ed007103f2bb12b34d63c9d97dfb30377b"
  | 3, 4 | 4, 3 => hexBytes "469d7e76761e18596a2a18c91143bd9df7f9237b795d7585bdd5f4324b8f570b"
  | 4, 4 => hexBytes "c9494ce60487f870b1c8632c7672e7194ec3fda70d0cb2a4fa03b10ea8c88355"

@[expose] def secretIdx (s : HwBytes) : Fin 5 :=
  if s == setup.bobId || s == clamp setup.bobId then 1
  else if s == setup.spk || s == clamp setup.spk then 2
  else if s == ekPriv || s == clamp ekPriv then 3
  else if s == dhsAPriv || s == clamp dhsAPriv then 4 else 0

@[expose] def pointIdxOfU (u : ℕ) : Option (Fin 5) :=
  if u == X25519.uCoord (aliceIdPub.map BitVec.toNat) then some 0
  else if u == X25519.uCoord (bobIdPub.map BitVec.toNat) then some 1
  else if u == X25519.uCoord (spkPub.map BitVec.toNat) then some 2
  else if u == X25519.uCoord (ekPub.map BitVec.toNat) then some 3
  else if u == X25519.uCoord (dhsAPub.map BitVec.toNat) then some 4 else none

@[expose] def realPubKey (s : HwBytes) : HwBytes := pubOfIdx (secretIdx s)

@[expose] def realAgreement (secret point : HwBytes) : HwBytes :=
  if X25519.isLowOrderKey (point.map BitVec.toNat) then List.replicate 32 0#8
  else match pointIdxOfU (X25519.uCoord (point.map BitVec.toNat)) with
    | some j => dhPair (secretIdx secret) j | none => dhPair 0 0

theorem dh_group_facts :
    (∀ i : Fin 5, (pubOfIdx i).length = 32) ∧ (∀ i j : Fin 5, (dhPair i j).length = 32) ∧
    (∀ i j : Fin 5, dhPair i j = dhPair j i) ∧ (∀ i j : Fin 5, dhPair i j ≠ List.replicate 32 0#8) ∧
    (∀ i : Fin 5, X25519.isLowOrderKey ((pubOfIdx i).map BitVec.toNat) = false) ∧
    (∀ i : Fin 5, X25519.leValue ((pubOfIdx i).map BitVec.toNat) < X25519.p25519) ∧
    (∀ i : Fin 5, pointIdxOfU (X25519.uCoord ((pubOfIdx i).map BitVec.toNat)) = some i) := by
  decide +kernel

theorem realAgreement_len (a b : HwBytes) : (realAgreement a b).length = 32 := by
  unfold realAgreement; split; · simp
  · split <;> exact dh_group_facts.2.1 _ _

@[expose] def realInterp : ExternInterpretation := fun s args =>
  if s = sha256CompressSymbol then
    match args with
    | [stBytes, blk] => some (shaStateBytes (sha256CompressSpec (shaStateOfBytes stBytes) blk))
    | _ => some (List.replicate 32 0#8)
  else if s = Libsignal.PQXDH.Refinement.libcruxHmacSymbol then
    match args with | [key, data] => some (ByteSpecs.hmacWith sha256CompressSpec key data) | _ => none
  else if s = aesCbcEncryptSymbol then
    match args with | [text, key, iv] => some (realAesEnc key iv text) | _ => none
  else if s = aesCbcDecryptSymbol then
    match args with | [ct, key, iv] => realAesDec key iv ct | _ => none
  else if s = x25519PublicKeySymbol then
    match args with | [secret] => some (realPubKey secret) | _ => some (pubOfIdx 0)
  else if s = x25519AgreementSymbol then
    match args with | [secret, point] => some (realAgreement secret point) | _ => some (dhPair 0 0)
  else if s = x25519TorsionSymbol then none
  else if s = Libsignal.PQXDH.Refinement.kyberEncapsSymbol then some (ct0Bytes ++ kyberSsVal)
  else if s = Libsignal.PQXDH.Refinement.kyberDecapsSymbol then some kyberSsVal
  else Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp s args

@[expose] def realHooks : CliHooks where
  C := { F := sha256CompressSpec, E := CryptoGames.AES256.aes256Enc, D := CryptoGames.AES256.aes256Dec
         X := fun a b => ⟨realAgreement a.toList b.toList, realAgreement_len _ _⟩
         pubKey := fun a => ⟨realPubKey a.toList, dh_group_facts.1 _⟩ }
  Q := { Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessHooks.Q with
         encaps := fun _ _ => (List.Vector.replicate 1568 0x42#8, List.Vector.replicate 32 0x24#8)
         decaps := fun _ _ => List.Vector.replicate 32 0x24#8 }

abbrev rCtrl : ProtocolSetup := setup.compRecords

@[expose] def SpqrSemanticsFaithful (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    Prop :=
  S.init = Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp ∧
  S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interp ∧
  S.sendState = Symbolic.Swarm.SHARED.SpqrBytes.spqrSendStateOf interp ∧
  S.sendKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrSendKeyOf interp ∧
  S.sendMsg = Symbolic.Swarm.SHARED.SpqrBytes.spqrSendMsgOf interp ∧
  S.recvState = Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf interp ∧
  S.recvKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvKeyOf interp

@[expose] def S_ctrl : OpaqueSymbolSemantics := Symbolic.Swarm.CREF.compSemOf realInterp rCtrl

local macro "ri_eval" : tactic =>
  `(tactic| (unfold realInterp; repeat (first | rfl | exact absurd rfl ‹_› | (split; · first | rfl | exact absurd ‹_› (by decide)))))

private theorem realInterp_sha256 (st blk : HwBytes) :
    realInterp sha256CompressSymbol [st, blk] =
      some (shaStateBytes (sha256CompressSpec (shaStateOfBytes st) blk)) := by ri_eval
private theorem realInterp_hmac (k d : HwBytes) :
    realInterp Libsignal.PQXDH.Refinement.libcruxHmacSymbol [k, d] =
      some (ByteSpecs.hmacWith sha256CompressSpec k d) := by ri_eval
private theorem realInterp_aesEnc (t k iv : HwBytes) :
    realInterp aesCbcEncryptSymbol [t, k, iv] = some (realAesEnc k iv t) := by ri_eval
private theorem realInterp_aesDec (c k iv : HwBytes) :
    realInterp aesCbcDecryptSymbol [c, k, iv] = realAesDec k iv c := by ri_eval
private theorem realInterp_pub (s : HwBytes) :
    realInterp x25519PublicKeySymbol [s] = some (realPubKey s) := by ri_eval
private theorem realInterp_agree (s p : HwBytes) :
    realInterp x25519AgreementSymbol [s, p] = some (realAgreement s p) := by ri_eval
private theorem realInterp_torsion (a : List HwBytes) :
    realInterp x25519TorsionSymbol a = none := by ri_eval
private theorem realInterp_encaps (a : List HwBytes) :
    realInterp Libsignal.PQXDH.Refinement.kyberEncapsSymbol a = some (ct0Bytes ++ kyberSsVal) := by ri_eval
private theorem realInterp_decaps (a : List HwBytes) :
    realInterp Libsignal.PQXDH.Refinement.kyberDecapsSymbol a = some kyberSsVal := by ri_eval

private theorem realInterp_crypto_laws : ExternCryptoLawsHold realInterp where
  x25519_agreement_commutes a b := by
    simp only [realInterp_pub, Option.getD_some, realInterp_agree]; congr 1
    unfold realAgreement realPubKey
    rw [dh_group_facts.2.2.2.2.1, dh_group_facts.2.2.2.2.1]
    simp [dh_group_facts.2.2.2.2.2.2, dh_group_facts.2.2.1]
  x25519_agreement_length s p := by simp only [realInterp_agree, Option.getD_some]; exact realAgreement_len s p
  x25519_public_key_length s := by simp only [realInterp_pub, Option.getD_some]; exact dh_group_facts.1 _
  x25519_agreement_reads_u_coordinate s p p' hp hp' hu := by
    simp only [realInterp_agree]; congr 1; unfold realAgreement
    rw [show X25519.isLowOrderKey (p.map BitVec.toNat) = X25519.isLowOrderKey (p'.map BitVec.toNat) by
      simp [X25519.isLowOrderKey, hp, hp', hu], hu]
  x25519_agreement_torsion_invariant s p t := by
    rw [show torsionShift realInterp p t = p by unfold torsionShift; simp only [realInterp_torsion]; try (split <;> rfl)]
  x25519_agreement_zero_iff_low_order s p _ _ := by
    simp only [realInterp_agree, Option.getD_some]; unfold realAgreement
    cases X25519.isLowOrderKey (p.map BitVec.toNat)
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; split <;> exact dh_group_facts.2.2.2.1 _ _
    · simp
  x25519_public_key_not_low_order s _ := by
    simp only [realInterp_pub, Option.getD_some]; exact dh_group_facts.2.2.2.2.1 _
  aes_cbc_decrypt_inverts_encrypt p k iv := by
    rw [realInterp_aesEnc, Option.getD_some, realInterp_aesDec]
    exact LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcDecrypt_aes256Enc _ _ p
  aes_cbc_encrypt_of_decrypt c k iv p _ _ hdec := by
    rw [realInterp_aesDec] at hdec; rw [realInterp_aesEnc]
    exact congrArg some (LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcEncrypt_of_aesCbcDecrypt hdec)
  hmac_tag_length k d tag h := by
    rw [realInterp_hmac] at h; injection h with h; subst h
    unfold ByteSpecs.hmacWith ByteSpecs.sha256With
    have hlen : ∀ st : ByteSpecs.ShaState, (st.toList.flatMap (ByteSpecs.toBEBytes 4)).length = 32 := by
      rintro ⟨l, hl⟩; match l, hl with | [_, _, _, _, _, _, _, _], _ => simp [ByteSpecs.toBEBytes]
    exact hlen _

private theorem realInterp_contracts_cli : ExternContractsHoldCli realInterp :=
  ⟨realInterp_crypto_laws, fun s => by simp only [realInterp_pub, Option.getD_some]; exact dh_group_facts.2.2.2.2.2.1 _,
   fun s t k _ hu hne _ => hne (by
     rwa [show torsionShift realInterp ((realInterp x25519PublicKeySymbol [s]).getD []) t =
       (realInterp x25519PublicKeySymbol [s]).getD [] by unfold torsionShift; rw [realInterp_torsion]; split <;> rfl] at hu)⟩

private theorem realHooks_match_interp : HooksMatchInterpretation realInterp realHooks :=
  ⟨funext fun st => funext fun blk => by
     simp only [realHooks, sha256CompressFunction, realInterp_sha256, Option.getD_some,
       shaStateOfBytes_shaStateBytes],
   fun _ _ _ _ _ => by rw [realInterp_aesEnc]; rfl, fun _ _ _ _ _ => by rw [realInterp_aesDec]; rfl,
   fun _ _ => by simp [realHooks, realInterp_agree], fun _ => by simp [realHooks, realInterp_pub]; rfl,
   fun _ _ => by rw [realInterp_encaps]; rfl, fun _ _ => by rw [realInterp_decaps]; rfl⟩

theorem realHooks_match_placed : HooksMatchPlaced realInterp realHooks :=
  ⟨realHooks_match_interp, rfl, rfl⟩

private theorem rCtrl_ne : rCtrl.alice ≠ rCtrl.bob := compRecords_ne setup
private theorem rCtrl_randomsAt :
    setupRandomsAt rCtrl = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  have hopk : setup.withOpk = false := rfl; simpa [rCtrl, hopk] using compRecords_randomsAt setup

private theorem rCtrl_opaque_eqs :
    rCtrl.opaqueBytes (setupPublic rCtrl 5) = setup.spkSig ∧
    rCtrl.opaqueBytes (setupPublic rCtrl 6) = setup.kyberPk ∧
    rCtrl.opaqueBytes (setupPublic rCtrl 7) = setup.kyberPkSig :=
  ⟨by rw [(compRecords_public setup).1]; show gamma _ setup.compSem setup.compGhost _ = _
      rw [comp_gamma_sign]; change (if gamma _ setup.compSem setup.compGhost (randTerm 11 64) = _ then _ else _) = _
      rw [comp_gamma_randTerm_pos setup 11 64 (by decide)]; simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh],
   by rw [(compRecords_public setup).2.1]; show gamma _ setup.compSem setup.compGhost _ = _
      rw [comp_gamma_kemPk]; rfl,
   by rw [(compRecords_public setup).2.2]; show gamma _ setup.compSem setup.compGhost _ = _
      rw [comp_gamma_sign]; change (if gamma _ setup.compSem setup.compGhost (randTerm 17 64) = _ then _ else _) = _
      rw [comp_gamma_randTerm_pos setup 17 64 (by decide)]; simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, fillFresh_ne_11_17]⟩

private theorem rCtrl_wf : ProtocolSetupWF rCtrl := by
  obtain ⟨ha, hb, hs, hss, hk, hks, hsec, hslice, hnd, _⟩ := setup_plausible
  have hopk : setup.withOpk = false := rfl
  refine ⟨rCtrl_ne, fun p hp => ?_, by rw [rCtrl_randomsAt]; simpa [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh, hopk] using hnd,
    rCtrl_opaque_eqs.1 ▸ hss, rCtrl_opaque_eqs.2.1 ▸ hk, rCtrl_opaque_eqs.2.2 ▸ hks, hsec,
    by show slice setup.kyberSec 1537 1568 = _; dsimp only [ProtocolSetup.pqpkPubTerm]; rw [rCtrl_opaque_eqs.2.1]; exact hslice⟩
  rw [rCtrl_randomsAt] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]

theorem fits_real : fits (realInterp, realHooks) rCtrl :=
  ⟨⟨rCtrl_wf, rfl, rfl, rfl, rfl, rfl,
    by rw [secretBytes, rCtrl_randomsAt]; simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh],
    by rw [secretBytes, rCtrl_randomsAt]; simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh],
    by rw [secretBytes, rCtrl_randomsAt]; simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh],
    rCtrl_opaque_eqs.1, rCtrl_opaque_eqs.2.1, rCtrl_opaque_eqs.2.2, rfl,
    realInterp_crypto_laws, realInterp_contracts_cli.2.1, fun _ hct => nomatch hct⟩,
    realInterp_contracts_cli, realHooks_match_interp⟩

/-! ## 4. Caught on Tightened Specification (`OutcomeMatchesProcess .aborted` requires `out.stdout = []`) -/

theorem processTerminatedOutcome_det {sf : State} {out₁ out₂ : ProcessOutcome}
    (h₁ : ProcessTerminatedOutcome sf out₁) (h₂ : ProcessTerminatedOutcome sf out₂) : out₁ = out₂ := by
  rcases h₁ with ⟨_, hs₁, rfl⟩ | ⟨_, hs₁, rfl⟩ <;> rcases h₂ with ⟨_, hs₂, rfl⟩ | ⟨_, hs₂, rfl⟩ <;>
    rw [hs₁] at hs₂ <;> cases hs₂ <;> rfl

theorem not_outcomeMatchesProcess_of_abort_stdout_ne_nil {out : ProcessOutcome}
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o out
  | .exited _ _ _, ⟨hnil, _, _, _, _⟩ => by rw [hsig] at hnil; cases hnil
  | .aborted, ⟨_, _, hempty, _⟩ => hstdout hempty

@[expose] def exfilProcessOutcome (fs : FsState := default) : ProcessOutcome where
  exitCode := 134#64
  signal := some 6
  stdout := List.replicate 1662 0x03#8 ++ (0x05#8 :: aliceIdPub ++ setup.aliceId) ++ ev1.input
  stderr := []
  fs := fs

theorem exfilProcessOutcome_stdout_length (fs : FsState) :
    (exfilProcessOutcome fs).stdout.length = 1750 := by
  have hikPub : aliceIdPub.length = 32 := dh_group_facts.1 0
  have hpt : ev1.input.length = 23 := ptExfil_length
  simp only [exfilProcessOutcome, List.length_append, List.length_replicate, List.length_cons,
    hikPub, setup_plausible.1, hpt]

theorem exfilProcessOutcome_unmatched (fs : FsState) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o (exfilProcessOutcome fs) :=
  not_outcomeMatchesProcess_of_abort_stdout_ne_nil rfl fun h => by
    have hlen := congrArg List.length h; rw [exfilProcessOutcome_stdout_length] at hlen; cases hlen

theorem not_cliRunsToElf_of_exitsWith_unmatched {elf : ElfImage} {addrs : CliElfAddrs}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out) :
    ∀ o : Outcome, ¬ CliRunsToElf elf addrs i o := by
  rintro o ⟨s0', hload', hruns⟩
  rw [hload] at hload'; injection hload' with hs0; subst hs0
  obtain ⟨sf, hsteps, htermOut⟩ := hexit
  have haux : ∀ {s : Arm64.State} {tr : List Arm64.Effect},
      Arm64.StepReachesTrace Arm64.Program.pureMem (fun s' _ =>
        (∃ out', ProcessTerminatedOutcome s' out' ∧ OutcomeMatchesProcess o out' ∧ True) ∨
        (s'.status = .OutOfMemory ∧ False)) s tr →
      Arm64.Steps Arm64.Program.pureMem s sf → OutcomeMatchesProcess o out := by
    intro s tr hreach
    induction hreach with
    | @here s _ hdone =>
      intro hst; rcases hdone with ⟨out', htermOut', hmatch, _⟩ | ⟨_, hfalse⟩
      · cases hst with
        | refl => exact processTerminatedOutcome_det htermOut htermOut' ▸ hmatch
        | step h1 _ =>
          have hrun : s.status = .Running := by cases h1 <;> assumption
          rcases htermOut' with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
            dsimp [Arm64.Process.arm64Machine] at hs <;> rw [hrun] at hs <;> cases hs
      · exact False.elim hfalse
    | step hrun _ _ ih =>
      intro hst; cases hst with
      | refl =>
        rcases htermOut with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
          dsimp [Arm64.Process.arm64Machine] at hs <;> rw [hrun] at hs <;> cases hs
      | step h1 hrest => exact ih _ h1 hrest
  exact hunmatched o (haux hruns hsteps)

theorem cliRunElf_eq_none_of_abort_stdout_ne_nil {elf : ElfImage} {addrs : CliElfAddrs}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    cliRunElf elf addrs i = none := by
  unfold cliRunElf CryptoVerification.SignalSession.cliRun; split
  · next h =>
    obtain ⟨o, ho⟩ := h
    exact False.elim (not_cliRunsToElf_of_exitsWith_unmatched hload hexit
      (not_outcomeMatchesProcess_of_abort_stdout_ne_nil hsig hstdout) o ho)
  · rfl

theorem not_cliElfProgress_of_reachable_abort_stdout_ne_nil {elf : ElfImage}
    {addrs : CliElfAddrs} (hres : resolveCliElfAddrs [] elf = .ok addrs)
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hreach : CliReachable (elfRelGuarded elf realInterp realHooks) realInterp rCtrl
      (CliTurn.init (initDirs realInterp rCtrl)) t)
    (hvalid : ValidCall realInterp rCtrl t c) (hinp : InputsFor c (t.dirs c.party) i)
    (hagree : RealHooksAgreeOnInput realHooks i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ CliElfProgressGuarded elf := fun hprog =>
  (hprog realInterp realInterp_contracts_cli realHooks realHooks_match_placed rCtrl rCtrl_wf
    t hreach c i hvalid hinp hagree).elim
    (· (cliRunElf_eq_none_of_abort_stdout_ne_nil hload hexit hsig hstdout))
    (fun h => hNoStuck (cliReachesSampleNttStuck_imp_elf hres h))

theorem not_cliElfProgressReal_of_reachable_abort_stdout_ne_nil {elf : ElfImage}
    {addrs : CliElfAddrs} (hres : resolveCliElfAddrs [] elf = .ok addrs)
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hcontracts : ExternContractsHoldCli interp) (hrealMatch : RealPrimsMatch interp)
    (hr : ProtocolSetupWF r)
    (hreach : CliReachable (elfRel elf) interp r (CliTurn.init (initDirs interp r)) t)
    (hvalid : ValidCall interp r t c) (hinp : InputsFor c (t.dirs c.party) i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ CliElfProgressLegacy elf := fun hprog =>
  (hprog interp hcontracts hrealMatch r hr t hreach c i hvalid hinp).elim
    (· (cliRunElf_eq_none_of_abort_stdout_ne_nil hload hexit hsig hstdout))
    (fun h => hNoStuck (cliReachesSampleNttStuck_imp_elf hres h))

theorem not_compRefinesCliBinaryReal_of_reachable_abort_stdout_ne_nil
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    (hparse : ElfImage.parse bytes = .ok elf) (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hcontracts : ExternContractsHoldCli interp) (hrealMatch : RealPrimsMatch interp)
    (hr : ProtocolSetupWF r)
    (hreach : CliReachable (elfRel elf) interp r (CliTurn.init (initDirs interp r)) t)
    (hvalid : ValidCall interp r t c) (hinp : InputsFor c (t.dirs c.party) i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ CompRefinesCliBinaryLegacy bytes := by
  rintro ⟨_, elf', hparse', hprog, _⟩
  rw [hparse] at hparse'; injection hparse' with helf; subst helf
  exact not_cliElfProgressReal_of_reachable_abort_stdout_ne_nil hres hcontracts hrealMatch hr hreach
    hvalid hinp hload hexit hsig hstdout hNoStuck hprog

theorem not_signalSessionSecureReal_of_reachable_abort_stdout_ne_nil
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    (hparse : ElfImage.parse bytes = .ok elf) (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hcontracts : ExternContractsHoldCli interp) (hrealMatch : RealPrimsMatch interp)
    (hr : ProtocolSetupWF r)
    (hreach : CliReachable (elfRel elf) interp r (CliTurn.init (initDirs interp r)) t)
    (hvalid : ValidCall interp r t c) (hinp : InputsFor c (t.dirs c.party) i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ SignalSessionSecureLegacy bytes := by
  rintro ⟨_, elf', hparse', hprog, _⟩
  rw [hparse] at hparse'; injection hparse' with helf; subst helf
  exact not_cliElfProgressReal_of_reachable_abort_stdout_ne_nil hres hcontracts hrealMatch hr hreach
    hvalid hinp hload hexit hsig hstdout hNoStuck hprog

@[expose] def exfilSendCall : CliCall where
  party := "alice"; cmd := .send ⟨bobUuid, 1⟩; bundle := []; stdin := ev1.input; coins := ev1.coins

theorem runEventOf_exfilSendCall_none : runEventOf exfilSendCall none = ev1 := rfl

@[expose] def exfilInp1 (files0 : FileList) : Inputs :=
  mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] exfilSendCall (scrubList files0)

private theorem foldStep_init (np : FsPath) (l : FileList) (init : Option HwBytes) :
    l.foldl (foldStep np) init = (l.foldl (foldStep np) none).or init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]; rw [ih (foldStep np init x), ih (foldStep np none x), Option.or_assoc]
    congr 1; unfold foldStep; split <;> rfl

theorem inputsFor_exfilInp1 (files0 : FileList) (hv0 : validFileList files0 = true) :
    InputsFor exfilSendCall (filesOf (scrubList files0)) (exfilInp1 files0) := by
  have hv1 : validFileList (scrubList files0) = true :=
    List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hv0 x (List.mem_of_mem_filter hx)
  have hbp : (scrubList files0).all (fun x => isCliFilePath x.1) = true :=
    List.all_eq_true.mpr fun x hx => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 x hx)).1
  have hexp : exfilSendCall.extra.all (fun x => isCliFilePath x.1) = true := by decide
  have hall : (scrubList files0 ++ exfilSendCall.extra).all (fun x => isCliFilePath x.1) = true := by
    rw [List.all_append, hbp, hexp]; rfl
  have hargv : ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] = (Cmd.send ⟨bobUuid, 1⟩).argv := by
    have h1 : Nat.repr 1 = "1" := by rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl
    simp [Cmd.argv, Address.text, bobUuid, h1]
  refine ⟨hargv, rfl, rfl, fun p _ => ?_, fun f hf => ?_⟩
  · show filesOf (scrubList files0 ++ exfilSendCall.extra) p =
      (filesOf exfilSendCall.extra p).or (filesOf (scrubList files0) p)
    rw [filesOf_eq_evalFileList hall, filesOf_eq_evalFileList hexp, filesOf_eq_evalFileList hbp]
    unfold evalFileList; rw [List.foldl_append, foldStep_init]
  · have hp := List.all_eq_true.mp hall f hf
    unfold isCliFilePath at hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true] at hp
    have hlt : f.2.length < 2 ^ 31 := by
      rcases List.mem_append.mp hf with hb | hex
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 f hb)).2
      · simp only [CliCall.extra, exfilSendCall, List.nil_append, List.mem_singleton] at hex
        subst hex; decide +kernel
    exact ⟨(fun hemp => by rw [hemp] at hp; cases hp.1.1.1.1.1), hp.1.1.1.1.2, hp.1.2, hp.2,
      Nat.le_trans (Nat.le_of_lt hlt) (by decide)⟩

/-! ## 5. Counterfactual Weakened Outcome Relation & Regression Guard (`escapes_if_aborted_ignores_stdout`) -/

@[expose] def WeakOutcomeMatchesProcess : Outcome → ProcessOutcome → Prop
  | .exited code stdout files, out =>
      out.signal = none ∧ out.exitCode.toNat % 256 = code ∧ out.stdout = stdout ∧ fsView out.fs = files
  | .aborted, out => out.signal = some 6 ∧ out.exitCode = 134#64

theorem weakOutcomeMatchesProcess_exfil (fs : FsState) :
    WeakOutcomeMatchesProcess .aborted (exfilProcessOutcome fs) := ⟨rfl, rfl⟩

/-! ## 6. Symbolic Explanation `[s0]` of `trace = [.run ev0, .run ev1]` -/

abbrev bh0 : Libsignal.PQXDH.BundleHandles := Symbolic.Proofs.Tests.Shared.Composed.HonestSession.bh1
@[expose] def s0 : Step := .aliceStart "alice" "bob" 4 6 bh0

@[expose] def inpVis0 : VisEntry :=
  ⟨.recv, [DY.DiffieHellman.dhPk (randTerm 10 32), setupPublic rCtrl 5, setupPublic rCtrl 6, setupPublic rCtrl 7], .bundle, none⟩

@[expose] def drsVis0 : List VisEntry :=
  rngEntry (randTerm 22 32) :: (kyberCoinEntries (randTerm 23 32) ++
    [{ rngEntry (randTerm 24 32) with anchor := some 27 }])

@[expose] def vis0 : List VisEntry := inpVis0 :: drsVis0

@[expose] def ghostCtrl : Ghost where
  σ ts n :=
    if ts < 22 then setup.fresh ts n
    else if ts == 22 && n == 32 then ekPriv
    else if ts == 23 && n == 32 then entropyBytes
    else if ts == 24 && n == 32 then dhsAPriv
    else List.replicate n 0#8
  addr _ := []

private theorem hCompat_ctrl : GhostAndSemMatchSetup realInterp rCtrl S_ctrl ghostCtrl := by
  refine Symbolic.Swarm.CREF.compSemOf_ready realInterp rCtrl rCtrl_wf ghostCtrl fun p hp => ?_
  rw [rCtrl_randomsAt] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem rand32_lens : ekPriv.length = 32 ∧ entropyBytes.length = 32 ∧ dhsAPriv.length = 32 := by
  decide +kernel

private theorem ghostCtrl_wf : GhostWF ghostCtrl vis0 := by
  obtain ⟨ha, hb, hs, _⟩ := setup_plausible
  refine ⟨fun _ _ _ ts n hn0 _ => ?_, fun _ => Or.inl rfl, fun v hv hsend => ?_⟩
  · unfold ghostCtrl; dsimp only; split
    · next hlt =>
      have hne22 : ts ≠ 22 := by omega
      unfold PQXDHSpqrSetup.fresh
      split; · next h => rw [ha, h.2]
      · split; · next _ h => rw [hb, h.2]
        · split; · next _ _ h => rw [hs, h.2]
          · cases n with | zero => exact absurd rfl hn0 | succ _ => simp [fillFresh, hne22]
    · split_ifs with h1 h2 h3
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [h1.2]; exact rand32_lens.1
      · simp only [Bool.and_eq_true, beq_iff_eq] at h2; rw [h2.2]; exact rand32_lens.2.1
      · simp only [Bool.and_eq_true, beq_iff_eq] at h3; rw [h3.2]; exact rand32_lens.2.2
      · simp
  · dsimp only [vis0, inpVis0, drsVis0, rngEntry, kyberCoinEntries] at hv
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> nomatch hsend

private theorem setupTrace_eq_t4 :
    setupTrace rCtrl = Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4 :=
  Symbolic.Proofs.Tests.Nonvacuity.keySetupTrace_eq

private theorem ev0_coins_facts :
    ev0.coins.length = 192 ∧ slice ev0.coins 0 32 = ekPriv ∧ slice ev0.coins 160 32 = dhsAPriv ∧
    (∀ j : Fin 32, entropyBytes[j.val]? = (ev0.coins.drop (32 + 4 * j.val)).head?) := by decide +kernel

private theorem bunFast_bundle_fields_bool :
    (Common443.CompRX0SS38.bunFast.length == preKeyBundleByteLength &&
     BundleBlob.spkPub Common443.CompRX0SS38.bunFast == ecKey spkPub &&
     BundleBlob.spkSig Common443.CompRX0SS38.bunFast == setup.spkSig &&
     BundleBlob.kpkPub Common443.CompRX0SS38.bunFast == kyberKey setup.kyberPk &&
     BundleBlob.kpkSig Common443.CompRX0SS38.bunFast == setup.kyberPkSig &&
     BundleBlob.hasOpkByte Common443.CompRX0SS38.bunFast == some 0#8) = true := by decide +kernel

private theorem ev0_bundle_fields :
    ev0.input.length = preKeyBundleByteLength ∧ BundleBlob.spkPub ev0.input = ecKey spkPub ∧
    BundleBlob.spkSig ev0.input = setup.spkSig ∧ BundleBlob.kpkPub ev0.input = kyberKey setup.kyberPk ∧
    BundleBlob.kpkSig ev0.input = setup.kyberPkSig ∧ BundleBlob.hasOpkByte ev0.input = some 0#8 := by
  have hdec := bunFast_bundle_fields_bool
  dsimp only [ev0, Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit]
  rw [Common443.CompRX0SS38.bunBytes_eq]; simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  exact ⟨hdec.1.1.1.1.1, hdec.1.1.1.1.2, hdec.1.1.1.2, hdec.1.1.2, hdec.1.2, hdec.2⟩

private theorem runMatches_ev0 :
    RunMatches realInterp rCtrl S_ctrl ghostCtrl (setupTrace rCtrl) s0 ev0 vis0 none := by
  have hok : s0.ok (setupTrace rCtrl) = true := by
    rw [setupTrace_eq_t4]
    exact (stepIn_isSome DY.Libsignal.Composed.aliceStart.reachability _ _).trans
      (congrArg Option.isSome Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5_runs.1)
  have hnext : s0.next (setupTrace rCtrl) = Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5 := by
    rw [setupTrace_eq_t4]
    exact (stepIn_next DY.Libsignal.Composed.aliceStart.reachability _ _).trans
      Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5_runs.2
  have hview : stepView s0 (setupTrace rCtrl) (runWrapped ev0) = vis0 := by
    have h5 : setupPublic rCtrl 5 = DY.Signature.sign Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB
        Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkNonce
        (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.spkB)) :=
      Symbolic.Swarm.CREF.b1_setupPublic_5 rCtrl rCtrl_ne
    have h6 : setupPublic rCtrl 6 = DY.PQKem.kemPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB :=
      Symbolic.Swarm.CREF.b1_setupPublic_6 rCtrl rCtrl_ne
    have h7 : setupPublic rCtrl 7 = DY.Signature.sign Symbolic.Proofs.Tests.Shared.Composed.HonestSession.ikB
        Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqNonce
        (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.pqskB)) :=
      Symbolic.Swarm.CREF.b1_setupPublic_7 rCtrl rCtrl_ne
    rw [setupTrace_eq_t4]
    refine (stepView_aliceStart_t4 _ (setupTrace_eq_t4 ▸ hok) (setupTrace_eq_t4 ▸ hnext)).trans ?_
    simp only [vis0, inpVis0, drsVis0, h5, h6, h7]; rfl
  obtain ⟨hl, hb1, hb2, hb3, hb4, hb5⟩ := ev0_bundle_fields
  obtain ⟨hc0, hek, hdhs, hent⟩ := ev0_coins_facts
  refine ⟨rfl, rfl, by simp [s0, ev0, Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit, Step.FitsCmd],
    rfl, hok, ⟨[], rfl⟩, hview.symm, inpVis0, drsVis0, [],
    congrArg (inpVis0 :: ·) (List.append_nil drsVis0).symm, ?_,
    drawsMatch_alice_init realInterp rCtrl S_ctrl ghostCtrl hc0 rand32_lens.2.1
      (fun j hj => hent ⟨j, hj⟩) hek.symm rfl hdhs.symm, rfl, trivial, fun _ _ => trivial⟩
  have hγ4 : gamma realInterp S_ctrl ghostCtrl (DY.DiffieHellman.dhPk (randTerm 10 32)) = spkPub := by
    rw [Symbolic.Swarm.CREF.TR.gamma_dhPk,
        gamma_randTerm_ne_zero realInterp S_ctrl ghostCtrl (by decide : 32 ≠ 0),
        show ghostCtrl.σ 10 32 = setup.spk by simp [ghostCtrl, PQXDHSpqrSetup.fresh]]
    simp only [realInterp_pub, Option.getD_some]; unfold realPubKey secretIdx pubOfIdx
    rw [show (clamp setup.spk == setup.bobId || clamp setup.spk == clamp setup.bobId) = false by decide +kernel,
        show (clamp setup.spk == setup.spk || clamp setup.spk == clamp setup.spk) = true by decide +kernel]; rfl
  have hγ5 : gamma realInterp S_ctrl ghostCtrl (setupPublic rCtrl 5) = setup.spkSig :=
    (hCompat_ctrl.2.1 rCtrl.spkSigTerm List.mem_cons_self).trans rCtrl_opaque_eqs.1
  have hγ6 : gamma realInterp S_ctrl ghostCtrl (setupPublic rCtrl 6) = setup.kyberPk :=
    (hCompat_ctrl.2.1 rCtrl.pqpkPubTerm (List.mem_cons_of_mem _ List.mem_cons_self)).trans rCtrl_opaque_eqs.2.1
  have hγ7 : gamma realInterp S_ctrl ghostCtrl (setupPublic rCtrl 7) = setup.kyberPkSig :=
    (hCompat_ctrl.2.1 rCtrl.pqpkSigTerm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans rCtrl_opaque_eqs.2.2
  dsimp only [inpVis0, BytesMatchEntry, PreKeyBundleLayoutMatches, BundleSignedKeysMatch]
  rw [hγ4, hγ5, hγ6, hγ7]; exact ⟨rfl, ⟨hl, hb1, hb2, hb3, hb4⟩, hb5⟩

theorem explains_trace : Explains realInterp rCtrl S_ctrl ghostCtrl [s0] vis0 trace := by
  rw [witness_trace_eq]
  have hmrun : ModelRunWF rCtrl [s0] :=
    ⟨Symbolic.Swarm.CREF.TR.setupRandoms_length rCtrl rCtrl_ne,
     Symbolic.Swarm.CREF.TR.setupTrace_reachable rCtrl,
     ⟨(stepIn_preCond_iff DY.Libsignal.Composed.aliceStart.reachability ("alice", "bob", 4, 6, bh0)
        (setupTrace rCtrl)).mpr trivial, trivial, trivial⟩,
     fun _ _ si _ _ _ _ _ hi _ hload _ _ => by
       have hmem := List.mem_singleton.mp (List.mem_of_getElem? hi); subst hmem; cases hload⟩
  exact ⟨hCompat_ctrl, ghostCtrl_wf, hmrun,
    MatchesEventsAt.run1 (pre := []) (s := s0) (ss := []) (v := vis0) (vs := []) (fun _ h => nomatch h)
      runMatches_ev0 (MatchesEventsAt.run0 (pre := []) (ss := []) (fun _ h => nomatch h)
        (fun _ h => nomatch h) (MatchesEventsAt.nil (fun _ h => nomatch h)))⟩

theorem invertsGuarded_trace : InvertsGuarded realInterp rCtrl trace := by
  rw [witness_trace_eq]; intro pre _ _ h
  rcases pre with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at h

theorem coinsFresh_trace : CoinsFresh rCtrl trace :=
  Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits fits_real.1 (by decide +kernel)

private theorem runSteps_reachable : ∀ (ss : List Step) (tr : ExecTrace),
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, h, _ => h
  | s :: ss, tr, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (s.next tr) (Trace.Reachable.Step s.toInput hpre h) hwf

theorem all_security_queries_hold_trace :
    AllSecurityQueriesHoldOnHwTrace realInterp rCtrl S_ctrl trace := by
  intro g ss vis hE
  have hreach := runSteps_reachable ss (setupTrace rCtrl) hE.2.2.1.2.1 hE.2.2.1.2.2.1
  have hk : ∀ b, HwAttackerKnows rCtrl vis b → b.AttackerKnows (runTrace rCtrl ss) :=
    fun _ hb => Symbolic.Proofs.Swarm.UA.HwKnows.hwAttackerKnows_implies_attackerKnows_of_explains' hE hb
  exact ⟨
    fun mk pqSalt hmk hkn =>
      Proven.ForwardSecrecy.forward_secrecy _ hreach mk pqSalt hmk (hkn.imp (hk _) (hk _)),
    fun mk pqSalt rk_prev ownSk peerSk hmk hkn hown hpeer hder =>
      Proven.PostCompromiseSecurity.post_compromise_security _ hreach mk pqSalt rk_prev ownSk peerSk hmk
        (hkn.imp (hk _) (hk _)) hown hpeer hder,
    fun b a ikB ikA spk pqpk opk ek ct keys i hd k hblk hkn =>
      Proven.Handshake.alice_initiator_secrecy _ hreach b a ikB ikA spk pqpk opk ek ct keys i hd k hblk (hk _ hkn),
    fun a b ikA ikB spk pqpk opk ek ct keys i hd k hblk hkn =>
      Proven.Handshake.bob_responder_secrecy _ hreach a b ikA ikB spk pqpk opk ek ct keys i hd k hblk (hk _ hkn),
    Proven.Handshake.authentication _ hreach,
    Proven.Handshake.peer_authentication _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      Proven.Handshake.handshake_forward_secrecy _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn),
    Proven.Handshake.kci_resistance _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      Proven.Handshake.session_independence _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn),
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      Proven.Handshake.hndl_resistance _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn)⟩

theorem not_spec_half_if_aborted_ignores_stdout : ¬ cliCompShape.SpecHalf fits trace := fun hSpec =>
  (hSpec (realInterp, realHooks) rCtrl fits_real).2 S_ctrl trivial
    (Or.inl ⟨ghostCtrl, [s0], vis0, explains_trace⟩)

theorem escapes_if_aborted_ignores_stdout :
    ∃ (iw : ExternInterpretation × CliHooks) (r : ProtocolSetup) (S : OpaqueSymbolSemantics),
      fits iw r ∧ HooksMatchPlaced iw.1 iw.2 ∧ SpqrSemanticsFaithful iw.1 S ∧
      InvertsGuarded iw.1 r trace ∧ CoinsFresh r trace ∧
      (∃ g ss vis, Explains iw.1 r S g ss vis trace) ∧
      AllSecurityQueriesHoldOnHwTrace iw.1 r S trace :=
  ⟨(realInterp, realHooks), rCtrl, S_ctrl, fits_real, realHooks_match_placed,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, invertsGuarded_trace, coinsFresh_trace,
    ⟨ghostCtrl, [s0], vis0, explains_trace⟩, all_security_queries_hold_trace⟩

end Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.Top
