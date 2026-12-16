/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeInitiate
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey

/-!
# Top-Level `libsignal_cli_handshake` Subsystem Contracts (`Cli.Handshake`)

Assembles `handshake_initiate_of_dom_ok` (`Cli.HandshakeInitiate`) and
`handshake_decrypt_prekey_of_dom_ok` (`Cli.HandshakeDecryptPrekey`) into the unified
`CliHandshakeContracts` bundle matching `HrmSpecs.CliHrmContracts` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Handshake

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent fsEntries sepConj_emp sepExists_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliHandshakeInitCodeCtx CliTryDecryptCodeCtx
  handshakeInitiateSym handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps handshakeInitiateSpec handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (try_decrypt_with_state_of_sdeps)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitDom handshakeInitEval handshakeInitPhys handshakeInitSlots handshakeInitStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyDom handshakeDecPrekeyEval
  handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeDecPrekeyStack
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate (handshake_initiate_of_dom_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey (handshake_decrypt_prekey_of_try_dom_ok)

/-- Combined `Handshake` subsystem `AbiCallOk` bundle (`initiate` + `decrypt_prekey`) matching the
`Handshake` fields of `HrmSpecs.CliHrmContracts` (`Cli/MainRun.lean`). -/
structure CliHandshakeContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hops : CliHrmModelOps) (abortEnv : SepProp) : Prop where
  initiate_ok :
    ∀ sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa,
      AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
        (handshakeInitiateSpec m hops abortEnv sr rp lp sp ip bp np dr dl db df dt dsp
          ent rn rd ln ld c1 c2 c3 bdl tp pa sa)
  decrypt_prekey_ok :
    ∀ sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
      ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa,
      AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
        (handshakeDecryptPrekeySpec m hops abortEnv sr cp rp lp sp ip op skp kp np
          dct dr dl dsk df dt dsp ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa)

/-- Assembles `CliHandshakeContracts` over any `hops` whose domains refine `handshakeInitDom` and
`handshakeDecPrekeyDom`, parameterized over `htry` (no `CliTryDecryptCodeCtx` required). -/
theorem cliHandshakeContracts_of_try_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hinit : ctx ⊢ CliHandshakeInitCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hinit_dom : ∀ ent rn rd ln ld c1 c2 c3 bdl tp,
      hops.initDom ent rn rd ln ld c1 c2 c3 bdl tp →
      handshakeInitDom F K pops sops ent rn rd ln ld c1 c2 c3 bdl tp)
    (hdec_dom : ∀ ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      hops.decPrekeyDom ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp →
      handshakeDecPrekeyDom F K pops sops ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (hinit_eval : hops.initEval = handshakeInitEval F K pops sops := by rfl)
    (hdec_eval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hinit_phys : handshakeInitPhys pops sops ≤ hops.initPhys)
    (hinit_slots : handshakeInitSlots pops sops ≤ hops.initSlots)
    (hinit_stack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack)
    (hdec_phys : ∀ n, handshakeDecPrekeyPhys pops sops n ≤ hops.hrmPhys n)
    (hdec_slots : ∀ n, handshakeDecPrekeySlots pops sops n ≤ hops.hrmSlots n)
    (hdec_stack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack)
    (hmlkem : pops.allowMlKem := by trivial) :
    CliHandshakeContracts onExit pl ctx m hops abortEnv where
  initiate_ok := fun sr rp lp sp ip bp np dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa =>
    handshake_initiate_of_dom_ok m F K pops sops hops abortEnv sr rp lp sp ip bp np
      dr dl db df dt dsp ent rn rd ln ld c1 c2 c3 bdl tp pa sa
      hpl hctx hm hproto hs hinit_dom hinit_eval hinit_phys hinit_slots hinit_stack hinit hmlkem
  decrypt_prekey_ok := fun sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
      ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa =>
    handshake_decrypt_prekey_of_try_dom_ok m hpool F K pops sops hops abortEnv
      sr cp rp lp sp ip op skp kp np dct dr dl dsk df dt dsp
      ent pm ia rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp pa sa
      hpl hctx hm hproto hs htry hdec_dom hdec_eval
      (hdec_phys pm.serialized.length) (hdec_slots pm.serialized.length) hdec_stack
      ⟨AtomSep.emp, by rw [sepConj_emp]; exact habort ent⟩ hmlkem

/-- Assembles `CliHandshakeContracts` at exact `handshakeInitDom` and `handshakeDecPrekeyDom`. -/
theorem cliHandshakeContracts_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (abortEnv : SepProp) {abortPre : SepProp}
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hinit : ctx ⊢ CliHandshakeInitCodeCtx pl)
    (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∀ curEntries, abortEnv ∗ fsEntries .full curEntries ⊢ abortPre := by
      intro curEntries; exact sepExists_intro (fun c => abortEnv ∗ fsEntries .full c) curEntries)
    (hinit_dom : hops.initDom = handshakeInitDom F K pops sops := by rfl)
    (hdec_dom : hops.decPrekeyDom = handshakeDecPrekeyDom F K pops sops := by rfl)
    (hinit_eval : hops.initEval = handshakeInitEval F K pops sops := by rfl)
    (hdec_eval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hinit_phys : handshakeInitPhys pops sops ≤ hops.initPhys)
    (hinit_slots : handshakeInitSlots pops sops ≤ hops.initSlots)
    (hinit_stack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack)
    (hdec_phys : ∀ n, handshakeDecPrekeyPhys pops sops n ≤ hops.hrmPhys n)
    (hdec_slots : ∀ n, handshakeDecPrekeySlots pops sops n ≤ hops.hrmSlots n)
    (hdec_stack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        try_decrypt_with_state_of_sdeps m F K pops sops abortPre hpl hndef_mc hctx htryCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    CliHandshakeContracts onExit pl ctx m hops abortEnv :=
  cliHandshakeContracts_of_try_dom_ok m hpool F K pops sops hops abortEnv
    hpl hctx hinit hm hproto hs htry habort
    (fun _ _ _ _ _ _ _ _ _ _ h => hinit_dom ▸ h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => hdec_dom ▸ h)
    hinit_eval hdec_eval hinit_phys hinit_slots hinit_stack hdec_phys hdec_slots hdec_stack hmlkem

end LibsignalBinary.Proofs.Cli.Handshake
