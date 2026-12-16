/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.Defs
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.ImplTrace
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.MacGuardGen
import BugInjection.Proofs.Spec.Common.SendStepShared
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Real-Primitive Bad-MAC 3-Call Combinator & `VerifyMacSkipCli` Disproof

Provides the parameterized bad-MAC real-primitive specification-half combinator
`spec_half_real_badMac` (shared by `VerifyMacSkipCli` and `ImplicitRejectMacCli`) together with
`VerifyMacSkipCli`'s concrete DAG certificates, direct-ELF implementation half
`impl_half_real_of_three_calls_elf`, `spec_half_real`, `coinsFresh_verifyMacSkipCli_real`,
`cliSetupMatchesRealPinned_satisfiable`, and `not_signalSessionSecureReal_of_implHalf`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY (ExecTrace Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection
  (PQXDHSpqrSetup cliCompShapeReal cliCompShapeRealSpec
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned realPubKeysMatchTable_hb)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_concat gamma_litOf_eq)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers listCovers_mono noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (RealCoins38 SameSetupAsHB allDagCands38 anchorSfxs38 anchorSfxs38Of canonicalOut
   canonicalOut_eq_iniAliceOut canonicalStA canonicalStA_eq_iniAliceStartState cliEventsGen
   encOutFast gamma_o_ek_ct_real inDag_concat inDag_core38 inDag_litOf inDag_mono
   listCovers_bobTerms14 not_kyberMismatchOn_o_ct_real pk0Fast pkEkFast
   preKeyOuterMatches_of_sameSetupAsHB sentWireInnerBytes shapeFn38 spec_half_real3Call_of_gen
   ss_impl_half_real_of_three_calls_elf swap_and_mem_real38)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (acceptMsg40)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files hbBundle_blob_eq ssC2Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (not_memoCollisionOn_ms'_of_candHsBool)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Defs
  (cliEventsVMS cliEventsVMS_runs drop_sub_eight_append evRecvVMS msg38VmsFast msg38_vms
   msg38_vms_eq_fast msg38_vms_props ones8 ones8_len)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.ImplTrace
  (vmsC2Msg vmsInp0 vmsInp1 vmsInp2 vmsOut0 vmsOut1 vmsOut2 vms_ev2_eq vms_pqFromHonest)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
  (compKyberCt0Lit compKyberCt0_eq pk0Fast_eq pk0Lit pkEkFast_eq pkEkLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
  (sentWireInnerLit sentWireInner_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA (ck0Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (coreSingleCands38Lit encHmacLit tailDagCands38Lit)
open Symbolic.Swarm.CREF
open Symbolic.Swarm.CREF.TR.RecvRep (knows_litOf length_litOf)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (eventLoggedAt_iff_at? getEventAt_eq_at? length_nil_eq trunc8Length_eq_8 view_pack_none
   x25519Key_dhPk_eq)

/-! ## 1. Shared Concrete DAG Certificates & Bad-MAC Wire Checker -/

theorem sameSetupAsHB_vms : SameSetupAsHB Witnesses.VerifyMacSkipCli.setup where
  hopk := rfl
  haliceId := rfl
  hbobId := rfl
  hspk := rfl
  hkyberPk := by decide +kernel
  hkyberSk := by decide +kernel
  hregIdA := rfl
  hspkId := rfl
  hkpkId := rfl

def sentWireInnerBytes_val : HwBytes := sentWireInnerLit

theorem sentWireInnerBytes_eq : sentWireInnerBytes = sentWireInnerBytes_val :=
  sentWireInner_eq

def extraCsBadMac (badMac : HwBytes) : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := badMac }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerBytes ++ badMac } ]

def extraCsBadMacVal (badMac : HwBytes) : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := badMac }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerBytes_val ++ badMac } ]

def extraCsVms : List CandEntry := extraCsBadMac ones8

def coreSingleCands38Val : List CandEntry := coreSingleCands38Lit

def tailDagCands38Val : List CandEntry := tailDagCands38Lit

def anchorSfxs38Val : List HwBytes := anchorSfxs38Of ck0Lit

def extraCsVmsVal : List CandEntry := extraCsBadMacVal ones8

theorem allDagCands38_eq :
    allDagCands38 = coreSingleCands38Val ++ tailDagCands38Val :=
  Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.allDagCands38_eq

theorem anchorSfxs38_eq : anchorSfxs38 = anchorSfxs38Val :=
  Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits.anchorSfxs38_eq

theorem extraCsBadMac_eq (badMac : HwBytes) :
    extraCsBadMac badMac = extraCsBadMacVal badMac := by
  unfold extraCsBadMac extraCsBadMacVal
  rw [sentWireInnerBytes_eq]

theorem extraCsVms_eq : extraCsVms = extraCsVmsVal := extraCsBadMac_eq ones8

/-- Single-pass kernel checker verifying outer PreKey fields, honest inner SignalMessage fields,
and 8-byte bad-MAC tail replacement relative to `sentWireFast`. -/
def checkMsg38BadMac (badMac w₀ w₁ : HwBytes) : Bool :=
  match parsePreKeyWire w₀, parsePreKeyWire w₁ with
  | some q₀, some p =>
    decide (p.version = 4) &&
    decide (p.signedPreKeyId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId) &&
    decide (p.kyberPreKeyId = some Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId) &&
    decide (p.identityKey.take 33 = ecKey pk0Lit) &&
    decide (p.preKeyId = none) &&
    decide (p.baseKey.take 33 = ecKey pkEkLit) &&
    decide (p.kyberCiphertext = some (kyberKey compKyberCt0Lit)) &&
    decide (p.inner.ciphertext = q₀.inner.ciphertext) &&
    decide (p.inner.senderRatchetKey = q₀.inner.senderRatchetKey) &&
    decide (p.inner.counter = q₀.inner.counter) &&
    decide (p.inner.messageVersion = q₀.inner.messageVersion) &&
    decide (p.inner.pqRatchet = q₀.inner.pqRatchet) &&
    decide (p.message = q₀.message.take (q₀.message.length - 8) ++ badMac) &&
    decide (preKeySpqrIndex p = 1)
  | _, _ => false

theorem noCandCollisionHs38_of_badMac {badMac : HwBytes}
    (h : noCandCollisionHsBool
      ((coreSingleCands38Val ++ tailDagCands38Val) ++ extraCsBadMacVal badMac)
      (coreSingleCands38Val ++ tailDagCands38Val)
      anchorSfxs38Val = true) :
    noCandCollisionHsBool (allDagCands38 ++ extraCsBadMac badMac)
      allDagCands38 anchorSfxs38 = true := by
  rw [allDagCands38_eq, anchorSfxs38_eq, extraCsBadMac_eq]
  exact h

theorem noCandCollisionHs38_vms :
    noCandCollisionHsBool (allDagCands38 ++ extraCsVms) allDagCands38 anchorSfxs38 = true :=
  noCandCollisionHs38_of_badMac (by decide +kernel)

/-! ## 2. Parameterized Bad-MAC Symbolic Witness & `SpecHalf` Combinator -/

private theorem spqrHeaded_litOf (bs : HwBytes) : spqrHeaded (litOf bs) = false := by
  unfold spqrHeaded litOf
  simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]

private theorem take_sub_eight_append {a b : HwBytes} (hb : b.length = 8) :
    (a ++ b).take ((a ++ b).length - 8) = a := by
  rw [List.length_append, hb, Nat.add_sub_cancel, List.take_left' rfl]

private def xBadMacMsg (badMac : HwBytes) (tr₂ : ExecTrace)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) : DY.Bytes :=
  DY.Concat.concat (CompPrefixInvEnc.encWire tr₂ stA cl pq) (litOf badMac)

private def msgBadMac (badMac : HwBytes) (tr₂ : ExecTrace)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    DY.Libsignal.TripleRatchet.TRSignalMsg :=
  { CompRFaithfulInner.encParsedMsg tr₂ stA cl pq with mac := litOf badMac }

private def xBadMac (badMac : HwBytes) (r : Records) (tr₁ tr₂ : ExecTrace) (cl : Nat) :
    PreKeyRep :=
  let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  ⟨o.ek, o.ct, xBadMacMsg badMac tr₂ stA cl (tr₂.length + 2)⟩

private theorem parseTrSignalMsg_xBadMacMsg {badMac : HwBytes} (hlen : badMac.length = 8)
    (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    DY.Libsignal.TripleRatchet.parseTrSignalMsg (xBadMacMsg badMac tr₂ stA cl pq) =
      some (msgBadMac badMac tr₂ stA cl pq) := by
  have hl :
      (DY.Concat.concat (CompPrefixInvEnc.encWire tr₂ stA cl pq) (litOf badMac)).length -
          DY.Trunc.trunc8Length =
        (CompPrefixInvEnc.encWire tr₂ stA cl pq).length := by
    rw [DY.Concat.length_concat, length_litOf, hlen, trunc8Length_eq_8, Nat.add_sub_cancel]
  simp only [DY.Libsignal.TripleRatchet.parseTrSignalMsg, xBadMacMsg, hl, DY.Concat.split_concat]
  simp only [CompPrefixInvEnc.encWire, DY.Libsignal.TripleRatchet.trHonestWireMsg,
    bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]
  rfl

private theorem attackerKnows_xBadMacMsg {badMac : HwBytes} {tr tr₂ : ExecTrace}
    {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat}
    (hk : (CompPrefixInvEnc.encOut tr₂ stA cl pq).AttackerKnows tr) :
    (xBadMacMsg badMac tr₂ stA cl pq).AttackerKnows tr := by
  have hsp := DY.Concat.attacker_knows_split (CompPrefixInvEnc.encOut tr₂ stA cl pq)
    (CompPrefixInvEnc.encWire tr₂ stA cl pq).length tr hk
  rw [CompPrefixInvEnc.encOut, DY.Concat.split_concat] at hsp
  exact DY.Concat.attacker_knows_concat _ _ tr hsp.1 (knows_litOf badMac tr)

private theorem allSentNet_setupTrace (P : DY.Bytes → Prop) (r : ProtocolSetup) :
    MacGuardGen.AllSentNet 0 P (setupTrace r) :=
  Symbolic.BugInjection.Proofs.Common.SendStepShared.setupTrace_preserves
    (length_nil_eq ▸ MacGuardGen.allSentNet_self P Trace.nil)
    (fun _ n h => MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (RndE n) rfl))
    (fun _ m h => MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (NetE m) rfl))
    (fun _ me st h => MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (PQStE me st) rfl))
    (fun _ ev _ _ _ h => MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (PQEvE ev) rfl))
    r

private theorem allSentNet_iniAliceStartTr {P : DY.Bytes → Prop} {tr : ExecTrace}
    {a b : Participant} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (htr : MacGuardGen.AllSentNet 0 P tr) :
    MacGuardGen.AllSentNet 0 P (CompPrefixInvAlice.iniAliceStartTr tr a b o) := by
  unfold CompPrefixInvAlice.iniAliceStartTr
  dsimp only
  exact MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
    (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
      (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
        (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
          (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
            (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
              (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
                (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
                  (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) htr
                    (MacGuardGen.xnoSent_append_other _ (RndE 32) rfl))
                  (MacGuardGen.xnoSent_append_other _ (RndE 32) rfl))
                (MacGuardGen.xnoSent_append_other _ (RndE 32) rfl))
              (MacGuardGen.xnoSent_append_other _ (NetE _) rfl))
            (MacGuardGen.xnoSent_append_other _ (NetE _) rfl))
          (MacGuardGen.xnoSent_append_other _ (PQEvE _) rfl))
        (MacGuardGen.xnoSent_append_tr _ _ rfl))
      (MacGuardGen.xnoSent_append_other _ (CEvE _) rfl))
    (MacGuardGen.xnoSent_append_other _ (TRStE a _) rfl)

private theorem faithfulInner_xBadMacMsg {badMac : HwBytes} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr₂ : ExecTrace}
    {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {q₀ p : PreKeyFields}
    (hlen : badMac.length = 8)
    (hfi₀ : FaithfulInner interp S g (CompPrefixInvEnc.encOut tr₂ stA cl pq) q₀)
    (hct_eq : p.inner.ciphertext = q₀.inner.ciphertext)
    (hrk_eq : p.inner.senderRatchetKey = q₀.inner.senderRatchetKey)
    (hcnt_eq : p.inner.counter = q₀.inner.counter)
    (hver_eq : p.inner.messageVersion = q₀.inner.messageVersion)
    (hpq_eq : p.inner.pqRatchet = q₀.inner.pqRatchet)
    (hpm : p.message = q₀.message.take (q₀.message.length - 8) ++ badMac) :
    FaithfulInner interp S g (xBadMacMsg badMac tr₂ stA cl pq) p ∧
      p.message = gamma interp S g (xBadMacMsg badMac tr₂ stA cl pq) := by
  obtain ⟨m₀, hp₀, hwire₀, _, _, hct₀, hrk₀, hpq₀, hcnt₀, hver₀⟩ := hfi₀
  change DY.Libsignal.TripleRatchet.parseTrSignalMsg (Census443Defs.encOut tr₂ stA cl pq) =
    some m₀ at hp₀
  rw [CompRFaithfulInner.parseTrSignalMsg_encOut] at hp₀
  injection hp₀ with hm₀_eq; subst hm₀_eq
  have htake : p.message.take (p.message.length - 8) = q₀.message.take (q₀.message.length - 8) := by
    rw [hpm, take_sub_eight_append hlen]
  have hdrop : p.message.drop (p.message.length - 8) = badMac := by
    rw [hpm, drop_sub_eight_append hlen]
  have hγmsg : p.message = gamma interp S g (xBadMacMsg badMac tr₂ stA cl pq) := by
    rw [xBadMacMsg, gamma_concat, gamma_litOf_eq, hpm]
    have hw : (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).wire =
        CompPrefixInvEnc.encWire tr₂ stA cl pq := rfl
    rw [← hw, hwire₀]
  refine ⟨⟨msgBadMac badMac tr₂ stA cl pq, parseTrSignalMsg_xBadMacMsg hlen tr₂ stA cl pq, ?_⟩,
    hγmsg⟩
  refine ⟨?_, ?_, spqrHeaded_litOf badMac, ?_, ?_, ?_, ?_, ?_⟩
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).wire = _
    rw [htake]; exact hwire₀
  · change gamma interp S g (litOf badMac) = _
    rw [gamma_litOf_eq, hdrop]
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).ciphertext = _
    rw [hct_eq]; exact hct₀
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).ratchetKey = _
    rw [hrk_eq]; exact hrk₀
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).pqRatchet = _
    rw [hpq_eq]; exact hpq₀
  · change (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).counter.toNat = _
    rw [hcnt_eq]; exact hcnt₀
  · change (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).version.toNat = _
    rw [hver_eq]; exact hver₀

private theorem bobTerms_xBadMac_eq {badMac : HwBytes} (hlen : badMac.length = 8)
    (r : ProtocolSetup) (salts : List DY.Bytes) (p : PreKeyFields)
    (tr₁ tr₂ : ExecTrace) (cl : Nat) :
    let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
    let pq := tr₂.length + 2
    let x₀ : PreKeyRep := ⟨o.ek, o.ct, CompPrefixInvEnc.encOut tr₂ stA cl pq⟩
    bobTerms r salts p (xBadMac badMac r tr₁ tr₂ cl) = bobTerms r salts p x₀ := by
  intro o stA pq x₀
  have hbk : Refinement.bobKeys r p (xBadMac badMac r tr₁ tr₂ cl) = Refinement.bobKeys r p x₀ := rfl
  have hm1 : (xBadMac badMac r tr₁ tr₂ cl).msg = xBadMacMsg badMac tr₂ stA cl pq := rfl
  have hm2 : x₀.msg = Census443Defs.encOut tr₂ stA cl pq := rfl
  unfold bobTerms
  rw [hbk, hm1, hm2, parseTrSignalMsg_xBadMacMsg hlen, CompRFaithfulInner.parseTrSignalMsg_encOut]
  cases Refinement.bobKeys r p x₀ with
  | none => rfl
  | some keys => rfl

private theorem encOutFast_drop8_ne {badMac : HwBytes} (hne : encHmacLit.take 8 ≠ badMac) :
    encOutFast.drop (encOutFast.length - 8) ≠ badMac := by
  have henc : encOutFast = sentWireInnerLit ++ encHmacLit.take 8 :=
    congrArg
      (fun l => ((l.drop 43).headD
        { shapeTag := 0, ai := false, isPt := false, bytes := [] }).bytes)
      allDagCands38_eq
  have hlen8 : (encHmacLit.take 8).length = 8 := by decide
  rw [henc, drop_sub_eight_append hlen8]
  exact hne

private theorem checkMsg38BadMac_spec {badMac msg38 msg38Fast : HwBytes}
    (hmsgEq : msg38 = msg38Fast)
    (hcheck : checkMsg38BadMac badMac CompRPlantWire.sentWireFast msg38Fast = true) :
    ∃ q₀ p,
      parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀ ∧
      CompRFaithfulInner.InnerWireCanonical q₀ ∧
      parsePreKeyWire msg38 = some p ∧
      p.version = 4 ∧
      p.signedPreKeyId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId ∧
      p.kyberPreKeyId = some Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId ∧
      p.identityKey.take 33 = ecKey pk0Fast ∧
      p.preKeyId = none ∧
      p.baseKey.take 33 = ecKey pkEkFast ∧
      p.kyberCiphertext = some (kyberKey compKyberCt0) ∧
      p.inner.ciphertext = q₀.inner.ciphertext ∧
      p.inner.senderRatchetKey = q₀.inner.senderRatchetKey ∧
      p.inner.counter = q₀.inner.counter ∧
      p.inner.messageVersion = q₀.inner.messageVersion ∧
      p.inner.pqRatchet = q₀.inner.pqRatchet ∧
      p.message = q₀.message.take (q₀.message.length - 8) ++ badMac ∧
      preKeySpqrIndex p = 1 := by
  obtain ⟨q₀, hq₀, hcan₀⟩ := CompRPlantWire.sentWireBytes_innerWireCanonical.1
  have hq₀f : parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ := by
    rwa [CompRPlantWire.sentWireBytes_eq] at hq₀
  have hc := hcheck
  unfold checkMsg38BadMac at hc
  rw [hq₀f] at hc
  rcases hpf : parsePreKeyWire msg38Fast with _ | p
  · rw [hpf] at hc; cases hc
  rw [hpf] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hik⟩, hopk_p⟩, hbk_p⟩, hkc_p⟩,
      hct_eq⟩, hrk_eq⟩, hcnt_eq⟩, hver_eq⟩, hpq_eq⟩, hpm_p⟩, hidx_p⟩
  rw [← pk0Fast_eq] at hik
  rw [← pkEkFast_eq] at hbk_p
  rw [← compKyberCt0_eq] at hkc_p
  exact ⟨q₀, p, hq₀, hcan₀, hmsgEq ▸ hpf, hver, hspkId, hkpkId, hik, hopk_p, hbk_p, hkc_p,
    hct_eq, hrk_eq, hcnt_eq, hver_eq, hpq_eq, hpm_p, hidx_p⟩

private theorem spec_half_real_badMac_branchA
    {w : PQXDHSpqrSetup}
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat} {msg38 badMac : HwBytes} {q₀ p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned w iw r) (hSpqr : RealSpqrSemantics S)
    (hp : parsePreKeyWire msg38 = some p)
    (hbadLen : badMac.length = 8) (hdropNe : encHmacLit.take 8 ≠ badMac)
    (hpm_p : p.message = q₀.message.take (q₀.message.length - 8) ++ badMac) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let ms := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post
    MovesFrom InvisibleNoEffect (setupTrace r) pre →
    MovesFrom InvisibleNoEffect (m₀.next tr₁) mid →
    MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post →
    m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o →
    (∀ m ∈ ms, m.isSetup = false) →
    (runTraceMoves r ms).Reachable DY.Libsignal.Composed.reachability →
    CompSetupSecrecy.NoBrk r ms →
    (∀ v ∈ runVis r ms, v.kind ≠ .leak) →
    RealCoins38 iw.1 S g tr₁ tr₂ cl →
    ∀ {b' a' : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
      {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles}
      {pqIdx : Nat} {spqrMsgIdx : UInt32}
      (wb : CompSetupSecrecy.BobStartOk (runTraceMoves r ms) b' a' kh regA mh pqIdx spqrMsgIdx),
      PreKeyRecvMatches iw.1 r S g msg38 [wb.ek, wb.ct, wb.raw] → False := by
  intro tr₁ o m₀ tr₂ ms hpre hmid hpost hm₀ hns hreach hnb hnoleak_ms hpins
    b' a' kh regA mh pqIdx spqrMsgIdx wb hpm
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hB : r.bob = "bob" := hfit.2.2.2
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  let m₁ := Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))
  have henc : m₁.next tr₂ = CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl
      (tr₂.length + 2) :=
    CompRVariantFree38.encrypt_next_split38_eq (some (e, c')) hm₀ hmid rfl
  have hsn1 := MacGuardGen.allSentNet_runMoves_of_movesFrom hpre
    (allSentNet_setupTrace (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) r)
  have hsn_m0 : MacGuardGen.AllSentNet 0
      (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) (m₀.next tr₁) :=
    hm₀ ▸ allSentNet_iniAliceStartTr hsn1
  have hsn2 := MacGuardGen.allSentNet_runMoves_of_movesFrom hmid hsn_m0
  have hsn_m1 : MacGuardGen.AllSentNet 0
      (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) (m₁.next tr₂) :=
    MacGuardGen.allSentNet_encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))
      tr₂ hsn2 fun raw hls => by
        change lastSent tr₂ (m₁.next tr₂) = some raw at hls
        rw [henc, CompPrefixInvEnc.lastSent_encNextTr] at hls
        exact (Option.some.inj hls).symm
  have htr_ms : runTraceMoves r ms = (runMoves post (m₁.next tr₂)).1 := by
    rw [Symbolic.Swarm.CREF.xpl_runTrace_eq]
    change (runMoves ((pre ++ m₀ :: mid) ++ m₁ :: post) (setupTrace r)).1 = _
    rw [CompPrefixInvStruct.runMoves_append_fst, CompPrefixInvStruct.runMoves_append_fst,
        runMoves, runMoves]
  have hsn_ms : MacGuardGen.AllSentNet 0
      (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) (runTraceMoves r ms) :=
    htr_ms.symm ▸ MacGuardGen.allSentNet_runMoves_of_movesFrom hpost hsn_m1
  obtain ⟨t, me, peer, dhs, ns, m_pt, _, hsent_ev, hnet_wb, _⟩ :=
    MacGuardGen.BobStartOk.sentMac_of_no_leak hNe hns hreach hnb hnoleak_ms wb
  have hget_ev : (runTraceMoves r ms).getEventAt DY.Libsignal.TripleRatchet.TREvent (t + 3) =
      some (.Sent me peer dhs ns m_pt) := by
    rw [getEventAt_eq_at? (E := DY.Libsignal.TripleRatchet.TREvent)]
    have hat := (eventLoggedAt_iff_at? DY.Libsignal.TripleRatchet.TREvent (runTraceMoves r ms)
      (.Sent me peer dhs ns m_pt) (t + 3)).mp hsent_ev
    rw [hat]
  obtain ⟨raw, _, hnet_raw, hraw_eq⟩ :=
    hsn_ms (t + 3) (.Sent me peer dhs ns m_pt) (Nat.zero_le _) hget_ev rfl
  have h6 : (t + 3) + 3 = t + 6 := by omega
  rw [h6] at hnet_raw
  have hwb_raw : wb.raw = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2) := by
    have heq : some (CompInv.NetE wb.raw) = some (CompInv.NetE raw) :=
      hnet_wb.symm.trans hnet_raw
    injection heq with heq'
    injection heq' with heq''
    exact heq''.trans hraw_eq
  have hdEncOut : gamma iw.1 S g (CompPrefixInvEnc.encOut tr₂ (canonicalStA tr₁) cl
      (tr₂.length + 2)) = encOutFast :=
    (inDag_core38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hγ_wb : gamma iw.1 S g wb.raw = encOutFast := by
    rw [hwb_raw]
    have hstA : stA = canonicalStA tr₁ := canonicalStA_eq_iniAliceStartState hNe hB tr₁
    rw [hstA]
    exact hdEncOut
  obtain ⟨p', hp', _, _, hmsg_eq, _⟩ := hpm
  rw [hp] at hp'; injection hp' with hp_eq; subst hp_eq
  have hdrop_p : p.message.drop (p.message.length - 8) = badMac := by
    rw [hpm_p, drop_sub_eight_append hbadLen]
  rw [hmsg_eq, hγ_wb] at hdrop_p
  exact encOutFast_drop8_ne hdropNe hdrop_p

private theorem spec_half_real_badMac_branchB
    {w : PQXDHSpqrSetup}
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {blk₁ : List MachineEvent} {pre mid post : List Move}
    {hb : DY.Libsignal.PQXDH.BundleHandles} {shown cl e c' : Nat}
    {msg38 badMac : HwBytes} {q₀ p : PreKeyFields}
    (hw : SameSetupAsHB w) (hfit : CliSetupMatchesRealPinned w iw r)
    (hSpqr : RealSpqrSemantics S)
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀)
    (hcan₀ : CompRFaithfulInner.InnerWireCanonical q₀)
    (hp : parsePreKeyWire msg38 = some p)
    (hver : p.version = 4)
    (hspkId : p.signedPreKeyId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId)
    (hkpkId : p.kyberPreKeyId = some Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId)
    (hik : p.identityKey.take 33 = ecKey pk0Fast)
    (hopk_p : p.preKeyId = none)
    (hbk_p : p.baseKey.take 33 = ecKey pkEkFast)
    (hkc_p : p.kyberCiphertext = some (kyberKey compKyberCt0))
    (hct_eq : p.inner.ciphertext = q₀.inner.ciphertext)
    (hrk_eq : p.inner.senderRatchetKey = q₀.inner.senderRatchetKey)
    (hcnt_eq : p.inner.counter = q₀.inner.counter)
    (hver_eq : p.inner.messageVersion = q₀.inner.messageVersion)
    (hpq_eq : p.inner.pqRatchet = q₀.inner.pqRatchet)
    (hpm_p : p.message = q₀.message.take (q₀.message.length - 8) ++ badMac)
    (hidx_p : preKeySpqrIndex p = 1)
    (hbadLen : badMac.length = 8)
    (hnoCand : noCandCollisionHsBool
      ((coreSingleCands38Val ++ tailDagCands38Val) ++ extraCsBadMacVal badMac)
      (coreSingleCands38Val ++ tailDagCands38Val) anchorSfxs38Val = true) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
    let ms₀ := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post
    let ms' := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post
    MovesFrom InvisibleNoEffect (setupTrace r) pre →
    MovesFrom InvisibleNoEffect (m₀.next tr₁) mid →
    MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post →
    m₀.next tr₁ = CompPrefixInvAlice.iniAliceStartTr tr₁ r.alice r.bob o →
    o.ek.AttackerKnows (runTraceMoves r ms₀) →
    o.ct.AttackerKnows (runTraceMoves r ms₀) →
    (CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)).AttackerKnows (runTraceMoves r ms₀) →
    CompRPreKeyWire.SendMatchesMoves iw.1 r S g CompRPlantWire.sentWireBytes
      (received tr₂ [e, c'] ++ [CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)]) →
    ExplainsMoves iw.1 r S
      Witnesses.Cheval26SmallSubgroupHighBitComp.who
      Witnesses.Cheval26SmallSubgroupHighBitComp.ok g ms₀
      ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) →
    RealCoins38 iw.1 S g tr₁ tr₂ cl →
    ∃ x ∈ preKeyRepresentations iw.1 r S g ms' msg38,
      ¬ BobStartCollision iw.1 r S g ms' p x := by
  intro tr₁ o m₀ tr₂ stA ms₀ ms' hpre hmid hpost hm₀ hekK hctK hencK hsm hex_mv hpins
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hB : r.bob = "bob" := hfit.2.2.2
  let pq := tr₂.length + 2
  have ho_canon : o = canonicalOut tr₁ := canonicalOut_eq_iniAliceOut hNe tr₁
  have hstA_canon : stA = canonicalStA tr₁ := canonicalStA_eq_iniAliceStartState hNe hB tr₁
  obtain ⟨hγ_ek_c, hγ_ct_c⟩ := gamma_o_ek_ct_real hfit.1.2.2 hpins
  have hγ_ek : gamma iw.1 S g o.ek = pkEkFast := by rw [ho_canon]; exact hγ_ek_c
  have hγ_ct : gamma iw.1 S g o.ct = compKyberCt0 := by rw [ho_canon]; exact hγ_ct_c
  have hout := preKeyOuterMatches_of_sameSetupAsHB hw hfit hp
    hver hspkId hkpkId hik hopk_p
  obtain ⟨_, _, _, _, _, hmsg₀⟩ := CompRX0Mem.sendMatches_append_inv hsm
    CompRX0SS38.sentWireBytes_len hq₀
  have hfi₀ := CompRFaithfulInner.faithfulInner_of_gamma_encOut_generic iw.1 S g tr₂ stA cl pq q₀
    rfl rfl hmsg₀.symm hcan₀
  obtain ⟨hfi, hγ_msg⟩ :=
    faithfulInner_xBadMacMsg hbadLen hfi₀ hct_eq hrk_eq hcnt_eq hver_eq hpq_eq hpm_p
  have hx_mem : xBadMac badMac r tr₁ tr₂ cl ∈ preKeyRepresentations iw.1 r S g ms' msg38 :=
    swap_and_mem_real38 (x := xBadMac badMac r tr₁ tr₂ cl) rfl hp hout
      hekK hctK (attackerKnows_xBadMacMsg hencK)
      (hbk_p.trans (congrArg ecKey hγ_ek.symm))
      (hkc_p.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm))
      hγ_msg hfi
  refine ⟨xBadMac badMac r tr₁ tr₂ cl, hx_mem, ?_⟩
  have hnkm : ¬ KyberMismatchOn iw.1 r S g p (xBadMac badMac r tr₁ tr₂ cl) :=
    not_kyberMismatchOn_o_ct_real hw hfit hpins rfl
  have hkeys : Refinement.bobKeys r p (xBadMac badMac r tr₁ tr₂ cl) = some o.keys :=
    CompRNoBSC.bobKeys_x0_eq_some hNe hopk_p (x25519Key_dhPk_eq _) rfl
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl pq
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
    CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl pq
      (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
  have henc_step : (Move.encrypt r.alice (tr₁.length + 8) cl pq
      (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
      CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl pq :=
    CompRVariantFree38.encrypt_next_split38_eq _ hm₀ hmid rfl
  have hsalt_mem : DY.Spqr.spqrChainKey o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
      (DY.Spqr.spqrIdx 1) ∈ honestSalts r ms' :=
    CompRNoBSC.spqrChainKey_mem_honestSalts_of_split rfl rfl hpre hmid hpost' henc_step
  have hnbomg := CompRNoBSC.not_bobOwnKeyMacGuess_x0 (i := iw.1) (S := S) (g := g)
    (known := fun u => u.AttackerKnows (runTraceMoves r ms'))
    hkeys (Or.inr hidx_p) hsalt_mem
  refine CompExcuse.not_bobStartCollision_of_parts hnkm ?_ hnbomg
  let x₀ : PreKeyRep := ⟨o.ek, o.ct, CompPrefixInvEnc.encOut tr₂ stA cl pq⟩
  rw [bobTerms_xBadMac_eq hbadLen r (honestSalts r ms') p tr₁ tr₂ cl]
  refine not_memoCollisionOn_ms'_of_candHsBool (extraCs := extraCsBadMac badMac)
    hw hfit hSpqr hex_mv.1.2.1.2.1 hex_mv.1.2.1.2.2.1.1
    hpre hmid hpost hm₀ hpins (fun u hu => ?_) (noCandCollisionHs38_of_badMac hnoCand)
  have hcore := inDag_core38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins
  have dPkEk := hcore.2.2.2.2.2.2.2.2.2.2.1
  have dKct := hcore.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dEncWire := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : allDagCands38 ⊆ allDagCands38 ++ extraCsBadMac badMac := List.subset_append_left _ _
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | hu_bt
  · change ListCovers _ _ _ (gamma' iw.1 S g o.ek).memo
    rw [ho_canon]
    exact listCovers_mono hsub dPkEk.2
  · change ListCovers _ _ _ (gamma' iw.1 S g o.ct).memo
    rw [ho_canon]
    exact listCovers_mono hsub dKct.2
  · change ListCovers _ _ _ (gamma' iw.1 S g (xBadMacMsg badMac tr₂ stA cl pq)).memo
    unfold xBadMacMsg
    rw [hstA_canon]
    have dBad := inDag_litOf (interp := iw.1) (S := S) (g := g)
      (pts := [randTerm tr₂.length 32])
      (shapeFn := shapeFn38 iw.1 S g tr₁ tr₂ cl)
      (cs := allDagCands38 ++ extraCsBadMac badMac) (bs := badMac)
      (List.mem_append_right _ List.mem_cons_self)
    have dMsg := inDag_concat (inDag_mono hsub dEncWire) dBad rfl
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact dMsg.2
  · have hsalts := CompRNoBSC.honestSalts_split_eq rfl rfl hpre hmid hpost' henc_step
    rw [hsalts] at hu_bt
    have hmem14 :
        let seed := (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2
        let akeys := CompRNoBSC.encMsgKeys tr₂ stA cl pq
        let zkeys := DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey seed
        u ∈ [ o.keys.rk, o.keys.ck, o.keys.pqr, stA.cks, (CompPrefixInvEnc.encSt tr₂ stA cl).cks,
              akeys.cipherKey, akeys.macKey, akeys.iv, CompPrefixInvEnc.encMac tr₂ stA cl pq,
              randTerm tr₂.length 32,
              zkeys.cipherKey, zkeys.macKey, zkeys.iv,
              DY.Libsignal.TripleRatchet.computeMac zkeys.macKey stA.myIk stA.peerIk
                (CompPrefixInvEnc.encWire tr₂ stA cl pq) ] :=
      CompRNoBSC.mem_bobTerms_x0_iff (x₀ := x₀) hNe hopk_p
        (x25519Key_dhPk_eq _) rfl rfl u hu_bt
    rw [hstA_canon, ho_canon] at hmem14
    exact listCovers_mono hsub
      (listCovers_bobTerms14 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins hmem14)

/-- Generic real-primitive specification-half disproof for any 3-call bad-MAC PreKey witness
sharing the `Cheval26SmallSubgroupHighBitCli` setup whose Call 2 wire replaces the 8-byte MAC
tail of `sentWireBytes` with `badMac ≠ encHmacLit.take 8`. -/
theorem spec_half_real_badMac {w : PQXDHSpqrSetup} {msg38 msg38Fast c2Out badMac : HwBytes}
    (hw : SameSetupAsHB w)
    (hmsgEq : msg38 = msg38Fast)
    (hhead38 : msg38.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag)
    (hbadLen : badMac.length = 8)
    (hdropNe : encHmacLit.take 8 ≠ badMac)
    (hcheck : checkMsg38BadMac badMac CompRPlantWire.sentWireFast msg38Fast = true)
    (hnoCand : noCandCollisionHsBool
      ((coreSingleCands38Val ++ tailDagCands38Val) ++ extraCsBadMacVal badMac)
      (coreSingleCands38Val ++ tailDagCands38Val) anchorSfxs38Val = true) :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) (cliEventsGen msg38 c2Out) := by
  obtain ⟨q₀, p, hq₀, hcan₀, hp, hver, hspkId, hkpkId, hik, hopk_p, hbk_p, hkc_p,
    hct_eq, hrk_eq, hcnt_eq, hver_eq, hpq_eq, hpm_p, hidx_p⟩ :=
    checkMsg38BadMac_spec hmsgEq hcheck
  refine spec_half_real3Call_of_gen w msg38 c2Out hw hhead38 hp ?_ ?_
  · intro _iw _r _S _g _pre _mid _post _hb _shown _cl _e _c' hfit hSpqr
      _ _ _ _ _ hpre hmid hpost hm₀ hns hreach hnb hnoleak_ms hpins
      _ _ _ _ _ _ _ wb _ _ _ _ hpm
    exact spec_half_real_badMac_branchA hfit hSpqr hp hbadLen hdropNe hpm_p
      hpre hmid hpost hm₀ hns hreach hnb hnoleak_ms hpins wb hpm
  · intro _iw _r _S _g _blk₁ _pre _mid _post _hb _shown _cl _e _c' hfit hSpqr
      _ _ _ _ _ _ _ hpre hmid hpost hm₀ _ _ hekK hctK hencK hsm hex_mv hpins
    exact spec_half_real_badMac_branchB hw hfit hSpqr hq₀ hcan₀ hp hver hspkId hkpkId hik hopk_p
      hbk_p hkc_p hct_eq hrk_eq hcnt_eq hver_eq hpq_eq hpm_p hidx_p hbadLen hnoCand
      hpre hmid hpost hm₀ hekK hctK hencK hsm hex_mv hpins

/-! ## 3. `VerifyMacSkipCli` Real-Primitive `ImplHalf`, `SpecHalf`, and Security Refutation -/

/-- Direct-ELF real-primitive `ImplHalf` for `VerifyMacSkipCli` from three concrete CLI runs on
`elfRel` (zero `RealHooksAgreeOnInput` obligations). -/
theorem impl_half_real_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs vmsInp0 = some (vmsOut0 files0))
    (hRun1 : cliRunElf H addrs (vmsInp1 files0) = some (vmsOut1 files1))
    (hRun2 : cliRunElf H addrs vmsInp2 = some (vmsOut2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup)
      H cliEventsVMS :=
  ss_impl_half_real_of_three_calls_elf
    (w := Witnesses.VerifyMacSkipCli.setup)
    (by decide +kernel) realPubKeysMatchTable_hb rfl rfl rfl hbBundle_blob_eq
    (c2Msg := vmsC2Msg) (c2Out := ssC2Out) (ev2 := evRecvVMS)
    (by decide +kernel) (by decide +kernel) vms_pqFromHonest vms_ev2_eq cliEventsVMS_runs.symm
    H addrs files0 files1 files2 hValid0 hRun0 hRun1 hRun2

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
/-- Real-primitive specification half for `cliEventsVMS` under `CliSetupMatchesRealPinned`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup)
      cliEventsVMS :=
  spec_half_real_badMac sameSetupAsHB_vms msg38_vms_eq_fast msg38_vms_props.1 ones8_len
    (by decide) (by decide +kernel) (by decide +kernel)

/-- Coin freshness for `cliEventsVMS` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_verifyMacSkipCli_real :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup iw r →
      CoinsFresh r cliEventsVMS :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-- Satisfiability of `CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    Witnesses.VerifyMacSkipCli.setup (by decide +kernel)

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF `ImplHalf` for
`VerifyMacSkipCli`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup)
        elf cliEventsVMS) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness
    spec_half_real hi coinsFresh_verifyMacSkipCli_real

end Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof
