/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.StoresDropSpe
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.MdpCommon

/-!
# Narrow Context Helpers & Callee Drop-Glues for `Bug33` (`Bug33DecryptPrekeyBase`)

Extracts `.rodata` slices, `memcpy`, and the 3 narrow `drop_glue` contracts
directly from `Bug33DecryptPrekeyCtx pl` + `RuntimeLoadedCtx pl`, delegating
shared proofs and vtable projectors to `MdpCommon`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase

open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom dropGlueProcessPrekeyImplNoopSpec
  handshakeDecryptPrekeyAtom handshakeDropGlueSessionStructureAtom
  handshakeDropGlueSpeAtom messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (dropGlueSpeValSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.MdpCommon

export BugInjection.Proofs.Computational.Tier1a.MdpCommon (
  exit_outerSub
  vt_slot_load_session_of_vt vt_slot_store_session_of_vt
  vt_slot_get_id_kp_of_vt vt_slot_get_local_reg_of_vt
  vt_slot_save_id_of_vt vt_slot_is_trusted_id_of_vt
  vt_slot_get_opk_of_vt vt_slot_get_spk_of_vt
  vt_slot_get_kpk_of_vt vt_slot_mark_kpk_of_vt
)

/-! ## 1. `.rodata` & Runtime Extractions from `Bug33DecryptPrekeyCtx` -/

theorem bug33_ctx_outer_win {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) {startOff : Nat} {sub : CodeAtom}
    (hmem : (startOff, sub) ∈ bug33OuterWins := by decide) :
    ctx ⊢ CodeAtomLoaded sub
      (shiftAtomPl pl handshakeDecryptPrekeyAtom.id sub.id startOff) :=
  Entails.trans hctx <|
    Entails.trans (by unfold Bug33DecryptPrekeyCtx; sep_cancel)
      (subAtomsLoaded_mem hmem)

theorem bug33_ctx_mdp_win {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) {startOff : Nat} {sub : CodeAtom}
    (hmem : (startOff, sub) ∈ bug33MdpWins := by decide) :
    ctx ⊢ CodeAtomLoaded sub
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id sub.id startOff) :=
  Entails.trans hctx <|
    Entails.trans (by unfold Bug33DecryptPrekeyCtx; sep_cancel)
      (subAtomsLoaded_mem hmem)

theorem bug33_ctx_lanon_1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_1Atom pl :=
  Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel)

theorem bug33_ctx_lanon_89 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id)
      .discarded lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes :=
  Entails.trans
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl)

theorem bug33_ctx_cst16_20 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off20Atom.id)
      .discarded libsignal_cli_handshake_cst16_off20Atom.bytes :=
  Entails.trans
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl)

theorem bug33_ctx_cst16_30 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off30Atom.id)
      .discarded libsignal_cli_handshake_cst16_off30Atom.bytes :=
  Entails.trans
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl)

theorem bug33_memcpy_uninit_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  mdp_memcpy_uninit_ok dq srcBs hpl hrt

/-! ## 2. Narrow `drop_glue` Contracts Without `CliHrmLoadedCtx` -/

theorem bug33_drop_glue_ppi_noop_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueProcessPrekeyImplAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) :=
  mdp_drop_glue_ppi_noop_ok selfPtr dq st
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))

theorem bug33_drop_glue_spe_val_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (rv : SpeRuntimeVal)
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail
        m.freeStackNeed) :=
  mdp_drop_glue_spe_val_ok m selfPtr rv physAvail slotsAvail hpl hven
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel)) hrt hm

theorem bug33_drop_glue_session_structure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa
        m.freeStackNeed) :=
  mdp_drop_glue_session_structure_ok m selfPtr sd pa sa hpl hven
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel)) hrt hm

/-! ## 3. Sub-Atom Entry Helpers -/

theorem reaches_with_bug33Mdp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx P rest : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hmem : (startOff, subAtom) ∈ bug33MdpWins := by decide)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      [SepPersistent ctxSub] →
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ id off, plSub.veneerAt id off = none) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + offBv) P post :=
  reaches_with_subWindow subAtom startOff localOff hven
    (bug33_ctx_mdp_win hctx hmem) hoff hperm hk

theorem reaches_with_bug33Outer {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx P rest : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hmem : (startOff, subAtom) ∈ bug33OuterWins := by decide)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl handshakeDecryptPrekeyAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      [SepPersistent ctxSub] →
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ id off, plSub.veneerAt id off = none) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + offBv) P post :=
  reaches_with_subWindow subAtom startOff localOff hven
    (bug33_ctx_outer_win hctx hmem) hoff hperm hk

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
