/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug02.Carve
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# Shared Sub-Atoms, Tactics, & Combinators for `Bug02.Initiate{1..4}` (`Bug02.InitiateKit`)

Carves `bug02InitiateAtom` (`6404` B) into compact zero-hex `carveSubAtom` windows (`12`–`372` B),
and provides sub-window entry/exit/lifting helpers, reusable `opt_drop` lemmas, segment-based
`ptsToUninit` split/merge/repartition macros, batch `|==>` forget lemmas, and shared byte/word/key
lemmas across `Bug02/Initiate{1,2,3,4}.lean`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug02.InitiateKit

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left sepImp_intro sepImp_mp
  pers_dup ptsTo_uninit_of_full ptsTo_append bupd_mono bupd_intro
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair ChainKey)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrParamsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (noopRetSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers shiftAtomAddr
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reaches_blr_call reaches_materialize_uninit split_ptsTo_word64 split_ptsTo_word128
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initSpqrParams clampScalar_toList_eq
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields reaches_pers_extract split_ptsTo_word128_dq split_ptsTo_40_5x64
  publicKeyAt_as_wwq
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (HasCtx StripMdpSub)
open BugInjection.Proofs.Computational.Bug02.Carve (bug02InitiateAtom)

/-! ## 1. Zero-Hex Carved Sub-Windows of `bug02InitiateAtom` -/

local macro "def_b02_win " nm:ident okNm:ident off:num len:num : command =>
  `(@[expose] def $nm : CodeAtom := carveSubAtom bug02InitiateAtom "__b02_init" $off $len
    theorem $okNm : checkSubCodeAtom bug02InitiateAtom $nm $off = true := by rfl_kernel)

@[expose] def b02WinOptX20 : CodeAtom := carveSubAtom bug02InitiateAtom "__b02_opt" 0x120 0xc
@[expose] def b02WinOptX23 : CodeAtom := carveSubAtom bug02InitiateAtom "__b02_opt" 0x15d0 0xc

-- Stage 1 windows (`Initiate1`)
def_b02_win b02WinEpi  b02WinEpi_ok  0x034c 0x030
def_b02_win b02Win0000 b02Win0000_ok 0x0000 0x0c0
def_b02_win b02Win0100 b02Win0100_ok 0x0100 0x050
def_b02_win b02Win0150 b02Win0150_ok 0x0150 0x0a8
def_b02_win b02Win01f8 b02Win01f8_ok 0x01f8 0x040
def_b02_win b02Win02c4 b02Win02c4_ok 0x02c4 0x068
def_b02_win b02Win037c b02Win037c_ok 0x037c 0x02c

-- Stage 2 windows (`Initiate2`)
def_b02_win b02Win03a8 b02Win03a8_ok 0x03a8 0x090
def_b02_win b02Win0438 b02Win0438_ok 0x0438 0x030
def_b02_win b02Win0508 b02Win0508_ok 0x0508 0x0dc
def_b02_win b02Win05e4 b02Win05e4_ok 0x05e4 0x174
def_b02_win b02Win0758 b02Win0758_ok 0x0758 0x0f8
def_b02_win b02Win0850 b02Win0850_ok 0x0850 0x110
def_b02_win b02Win0960 b02Win0960_ok 0x0960 0x114

-- Stage 3 windows (`Initiate3`)
def_b02_win b02Win0b64 b02Win0b64_ok 0x0b64 0x020
def_b02_win b02Win0b84 b02Win0b84_ok 0x0b84 0x0d8
def_b02_win b02Win0c5c b02Win0c5c_ok 0x0c5c 0x0e0
def_b02_win b02Win0d3c b02Win0d3c_ok 0x0d3c 0x0e0
def_b02_win b02Win0e1c b02Win0e1c_ok 0x0e1c 0x0c4
def_b02_win b02Win0ee0 b02Win0ee0_ok 0x0ee0 0x0c8
def_b02_win b02Win0fa8 b02Win0fa8_ok 0x0fa8 0x080
def_b02_win b02Win1028 b02Win1028_ok 0x1028 0x070
def_b02_win b02Win1098 b02Win1098_ok 0x1098 0x078
def_b02_win b02Win1110 b02Win1110_ok 0x1110 0x078
def_b02_win b02Win1188 b02Win1188_ok 0x1188 0x094
def_b02_win b02Win121c b02Win121c_ok 0x121c 0x054

-- Stage 4 windows (`Initiate4`)
def_b02_win b02Win12e4 b02Win12e4_ok 0x12e4 0x07c
def_b02_win b02Win1360 b02Win1360_ok 0x1360 0x080
def_b02_win b02Win1474 b02Win1474_ok 0x1474 0x038
def_b02_win b02Win15b0 b02Win15b0_ok 0x15b0 0x048
def_b02_win b02Win15f8 b02Win15f8_ok 0x15f8 0x050
def_b02_win b02Win16b0 b02Win16b0_ok 0x16b0 0x048
def_b02_win b02Win16f8 b02Win16f8_ok 0x16f8 0x068
def_b02_win b02Win178c b02Win178c_ok 0x178c 0x048
def_b02_win b02Win17d4 b02Win17d4_ok 0x17d4 0x038
def_b02_win b02Win1864 b02Win1864_ok 0x1864 0x024

/-! ## 2. Sub-Window Entry/Exit, Callee Lifting, BLR, & Generic `opt_drop` -/

theorem liftB02SymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftB02AtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit
      ((shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff) ∗ ctx)
      spec := by
  rw [shiftAtomPl_atomAddr_ne pl bug02InitiateAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_b02Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hok : checkSubCodeAtom bug02InitiateAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr bug02InitiateAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hvenSub : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := bug02InitiateAtom.id) (subId := subAtom.id)
      (startOff := startOff) hven
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hvenSub)

theorem reaches_with_b02Sub_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl bug02InitiateAtom.id b02Win0000.id 0
      let ctxSub := CodeAtomLoaded b02Win0000 plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded b02Win0000 plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr b02Win0000.id + 0#64) (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id) P post := by
  have h0 : pl.atomAddr bug02InitiateAtom.id = pl.atomAddr bug02InitiateAtom.id + 0#64 :=
    (BitVec.add_zero _).symm
  rw [h0]
  exact reaches_with_b02Sub b02Win0000 0 0 hcode hven b02Win0000_ok rfl hperm hk

theorem exit_b02Sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) {P Q : SepProp} {post : BitVec 64 → SepProp} {pcSub : BitVec 64}
    (targetOff : BitVec 64) (hpc : pcSub = pl.atomAddr bug02InitiateAtom.id + targetOff)
    [hd : HasCtx ctx P] [hs : StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr bug02InitiateAtom.id + targetOff) (ctx ∗ Q) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

macro "b02_enter " w:ident "," s:term "," l:term "," hcode:term "," hven:term "," hok:term : tactic =>
  `(tactic| refine reaches_with_b02Sub $w $s $l $hcode $hven $hok (by decide)
      (by sep_frame; exact Entails.rfl) fun _ _ => ?_)

macro "b02_exit " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_b02Sub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]; try rfl)))

theorem b02_veneer_none {pl : LinkPlacement} (subAtom : CodeAtom) (startOff off : Nat)
    (h : ∀ id off, pl.veneerAt id off = none) :
    (shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff).veneerAt subAtom.id off = none :=
  shiftAtomPl_no_veneers h subAtom.id off

macro "b02_call " w:ident "," s:term "," off:term "," hven:term "," call:term : tactic =>
  `(tactic| (have h_b02_v := b02_veneer_none $w $s $off $hven; sym_call (liftB02SymOk $w $s $call); clear h_b02_v))

macro "b02_acall " w:ident "," s:term "," off:term "," hven:term "," call:term : tactic =>
  `(tactic| (have h_b02_v := b02_veneer_none $w $s $off $hven; sym_call (liftB02AtomOk $w $s $call); clear h_b02_v))

theorem b02_blr {onExit : ProcessOutcome → Prop} {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {callee : BitVec 64} {spec : AbiSpec} {cap : Nat}
    {nextPc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcall : AbiCallOk onExit callee ctx spec)
    (hsp : rb.sp.toNat % 16 = 0) (hlr : rb.x30 = nextPc := by rfl)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ Frame) post) :
    Reaches onExit callee P post :=
  Reaches.mono_pre hpre (reaches_blr_call hcall hsp hlr hcap Entails.rfl hcont)

private theorem b02_opt_drop_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {subAtom optAtom : CodeAtom} {localOff : Nat} {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hsub : ctx ⊢ CodeAtomLoaded subAtom pl)
    (hok : checkSubCodeAtom subAtom optAtom localOff = true)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hrun : ∀ [SepPersistent
        (CodeAtomLoaded optAtom (shiftAtomPl pl subAtom.id optAtom.id localOff) ∗ ctx)],
      (CodeAtomLoaded optAtom (shiftAtomPl pl subAtom.id optAtom.id localOff) ∗ ctx ⊢
        CodeAtomLoaded optAtom (shiftAtomPl pl subAtom.id optAtom.id localOff)) →
      AbiCallOk onExit dropFn
        (CodeAtomLoaded optAtom (shiftAtomPl pl subAtom.id optAtom.id localOff) ∗ ctx)
        noopRetSpec →
      Reaches onExit ((shiftAtomPl pl subAtom.id optAtom.id localOff).atomAddr optAtom.id + 0#64)
        ((CodeAtomLoaded optAtom (shiftAtomPl pl subAtom.id optAtom.id localOff) ∗ ctx) ∗
          regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
        (fun pc' => ⌜pc' = (shiftAtomPl pl subAtom.id optAtom.id localOff).atomAddr optAtom.id + 0xc#64⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            (CodeAtomLoaded optAtom (shiftAtomPl pl subAtom.id optAtom.id localOff) ∗ ctx) ∗
            regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame))
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr subAtom.id + BitVec.ofNat 64 (localOff + 0xc))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr subAtom.id + BitVec.ofNat 64 localOff) P post := by
  refine Reaches.mono_pre hpre ?_
  let plOpt := shiftAtomPl pl subAtom.id optAtom.id localOff
  let ctxOpt := CodeAtomLoaded optAtom plOpt ∗ ctx
  have hcodeOpt : ctx ⊢ CodeAtomLoaded optAtom plOpt :=
    Entails.trans hsub (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ ctxOpt :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hcodeOpt)
  have hpc0 : pl.atomAddr subAtom.id + BitVec.ofNat 64 localOff =
      plOpt.atomAddr optAtom.id + 0#64 := by
    dsimp only [plOpt]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  have hpc1 : plOpt.atomAddr optAtom.id + 0xc#64 =
      pl.atomAddr subAtom.id + BitVec.ofNat 64 (localOff + 0xc) := by
    dsimp only [plOpt]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc0]
  have hstep := @hrun inferInstance (sepConj_elim_left _ _)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hdrop)
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) (Reaches.bind hstep fun pc' => ?_)
  sym_open_inv as ⟨rb', hpc', hcs'⟩; rw [hpc', hpc1]
  exact Reaches.mono_pre (by sep_cancel) (hcont rb' hcs')

local macro "b02_opt_drop_run" rb:ident "," dropFn:ident "," rem:ident "," Frame:ident ","
    hsp:ident "," hx8:ident "," hdrop':ident : tactic =>
  `(tactic| (
    rw [regs_eq_of_fields $rb { $rb with x8 := $dropFn } (h8 := $hx8)]
    sym_branch hdz
    · sym_bind_regs r0
      refine Reaches.mono_pre ?_ (Reaches.refl _ _ _)
      refine Entails.trans ?_ (sepExists_intro _ r0)
      exact pure_sepConj_intro_left (by constructor <;> rfl) (by sep_perm)
    · sym_steps; sym_step; sym_bind_regs rC
      refine b02_blr (Frame := $Frame) (rb := rC) (cap := $rem) (nextPc := _ + 0xc#64)
        $hdrop' $hsp rfl (Nat.zero_le $rem)
        (by dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm)
        fun rb' hcs => Reaches.mono_pre ?_ (Reaches.refl _ _ _)
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine pure_sepConj_intro_left (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs) ?_
      dsimp only [noopRetSpec]; rw [show rC.sp = MachineRegs.sp $rb from rfl, emp_sepConj]; sep_perm))

theorem b02_opt_drop_x20 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {subAtom : CodeAtom} (localOff : Nat) {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn := by rfl)
    (hsub : ctx ⊢ CodeAtomLoaded subAtom pl := by assumption)
    (hok : checkSubCodeAtom subAtom b02WinOptX20 localOff = true := by decide)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame := by sep_frame; exact Entails.rfl)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr subAtom.id + BitVec.ofNat 64 (localOff + 0xc))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr subAtom.id + BitVec.ofNat 64 localOff) P post := by
  refine b02_opt_drop_core (optAtom := b02WinOptX20) hsub hok hdrop hpre ?_ hcont
  intro _ hcode hdrop'; b02_opt_drop_run rb, dropFn, rem, Frame, hsp, hx8, hdrop'

theorem b02_opt_drop_x23 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {subAtom : CodeAtom} (localOff : Nat) {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn := by rfl)
    (hsub : ctx ⊢ CodeAtomLoaded subAtom pl := by assumption)
    (hok : checkSubCodeAtom subAtom b02WinOptX23 localOff = true := by decide)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame := by sep_frame; exact Entails.rfl)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr subAtom.id + BitVec.ofNat 64 (localOff + 0xc))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr subAtom.id + BitVec.ofNat 64 localOff) P post := by
  refine b02_opt_drop_core (optAtom := b02WinOptX23) hsub hok hdrop hpre ?_ hcont
  intro _ hcode hdrop'; b02_opt_drop_run rb, dropFn, rem, Frame, hsp, hx8, hdrop'

/-! ## 3. Segment-Based `ptsToUninit` & Batch `|==>` Forgets -/

theorem ptsToUninit_split_segs (base : BitVec 64) (N : Nat) (ns : List Nat)
    (hN : listNatSum ns = N := by decide) (h64 : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit base N = UninitSegments base ns :=
  hN ▸ ptsToUninit_eq_segments ns base h64

macro "b02_split_uninit " p:term "," n:term "," segs:term : tactic =>
  `(tactic| (
    have h_b02_u := ptsToUninit_split_segs $p $n $segs
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h_b02_u
    sep_rw [h_b02_u]
    clear h_b02_u))

macro "b02_merge_uninit " p:term "," n:term "," segs:term : tactic =>
  `(tactic| (
    have h_b02_u := ptsToUninit_split_segs $p $n $segs
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h_b02_u
    sep_rw [← h_b02_u]
    clear h_b02_u))

macro "b02_repart_uninit " p:term "," n:term "," s1:term "," s2:term : tactic =>
  `(tactic| (
    have h_b02_u1 := ptsToUninit_split_segs $p $n $s1
    have h_b02_u2 := ptsToUninit_split_segs $p $n $s2
    have h_b02_u := h_b02_u1.symm.trans h_b02_u2
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h_b02_u
    sep_rw [h_b02_u]
    clear h_b02_u1 h_b02_u2 h_b02_u))

theorem bupd_u64 (p : BitVec 64) {v : BitVec 64} :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ptsTo_uninit_of_full p (leBytes64 v)

theorem bupd_u32 (p : BitVec 64) {v : BitVec 32} :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  ptsTo_uninit_of_full p (leBytes32 v)

theorem bupd_u8 (p : BitVec 64) {v : BitVec 8} :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 :=
  ptsTo_uninit_of_full p [v]

theorem bupd_u128 (p : BitVec 64) {v : BitVec 128} :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  ptsTo_uninit_of_full p (leBytes128 v)

theorem bupd_pts (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  h ▸ ptsTo_uninit_of_full p bs

theorem bupd_raw (p : BitVec 64) {bs : List (BitVec 8)} :
    ptsTo p .full bs ⊢ |==> ptsToUninit p bs.length :=
  ptsTo_uninit_of_full p bs

theorem bupd_pubKey (p : BitVec 64) {pk : PublicKey} :
    PublicKeyAt p .full pk ⊢ |==> ptsToUninit p 32 := by
  dsimp only [PublicKeyAt]
  exact pure_sepConj_elim_left fun _ => bupd_pts p (List.Vector.toList_length pk.bytes)

theorem bupd_privKey (p : BitVec 64) {sk : PrivateKey} :
    PrivateKeyAt p .full sk ⊢ |==> ptsToUninit p 32 := by
  dsimp only [PrivateKeyAt]
  exact pure_sepConj_elim_left fun _ => bupd_pts p (List.Vector.toList_length sk.bytes)

private theorem bupd_pair {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : C ⊢ |==> D) :
    A ∗ C ⊢ |==> (B ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj B D)

theorem bupd_keyPair (p : BitVec 64) {kp : KeyPair} :
    KeyPairAt p .full kp ⊢ |==> ptsToUninit p 64 := by
  dsimp only [KeyPairAt]
  refine pure_sepConj_elim_left fun _ => ?_
  have h := bupd_pair (bupd_pubKey p (pk := kp.publicKey))
    (bupd_privKey (p + 32#64) (sk := kp.privateKey))
  have hm := ptsToUninit_split_segs p 64 [32, 32]
  simp only [UninitSegments] at hm
  exact Entails.trans h (bupd_mono (by rw [hm]; exact Entails.rfl))

theorem bupd_chainKey (p : BitVec 64) {ck : ChainKey} :
    ChainKeyAt p .full ck ⊢ |==> ptsToUninit p 36 := by
  dsimp only [ChainKeyAt]
  refine pure_sepConj_elim_left fun _ => ?_
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have h := bupd_pair (bupd_pts p hk32) (bupd_u32 (p + 0x20#64) (v := ck.index))
  have hm := ptsToUninit_split_segs p 36 [32, 4]
  simp only [UninitSegments] at hm
  exact Entails.trans h (bupd_mono (by rw [hm]; exact Entails.rfl))

theorem bupd_spqrParams (p authPtr : BitVec 64) {pqrKey : List (BitVec 8)} {selfS : Bool}
    (hpqr32 : pqrKey.length = 32) :
    SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) ⊢
      |==> (ptsToUninit p 0x28 ∗ ptsToUninit authPtr 32) := by
  dsimp only [SpqrParamsOwn]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hl4, _, _, _⟩ => ?_
  have ha := bupd_pair (bupd_u64 p (v := authPtr))
    (bupd_pair (bupd_u64 (p + 8#64) (v := BitVec.ofNat 64 (initSpqrParams pqrKey selfS).authKey.length))
    (bupd_pair (bupd_u32 (p + 0x10#64) (v := (initSpqrParams pqrKey selfS).chainParams.maxJump))
    (bupd_pair (bupd_u32 (p + 0x14#64) (v := (initSpqrParams pqrKey selfS).chainParams.maxOooKeys))
    (bupd_pair (bupd_u32 (p + 0x18#64) (v := (initSpqrParams pqrKey selfS).direction.toI32))
    (bupd_pair (bupd_u32 (p + 0x1c#64) (v := (initSpqrParams pqrKey selfS).version.toI32))
    (bupd_pair (bupd_u32 (p + 0x20#64) (v := (initSpqrParams pqrKey selfS).minVersion.toI32))
    (bupd_pair (bupd_pts (p + 0x24#64) hl4)
      (bupd_pts authPtr (bs := (initSpqrParams pqrKey selfS).authKey) hpqr32))))))))
  have hm := ptsToUninit_split_segs p 0x28 [8, 8, 4, 4, 4, 4, 4, 4]
  simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hm
  refine Entails.trans ha (bupd_mono ?_)
  rw [hm]; sep_perm

macro "b02_forget " "[" ts:Lean.Parser.Tactic.rwRule,* "]" : tactic =>
  `(tactic| (
    sep_rw [$ts,*]
    try simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      AtomSep.length_leBytes64, AtomSep.length_leBytes32, AtomSep.length_leBytes128,
      Nat.reduceAdd]))

/-! ## 4. Shared Register, Frame-Bounds, & Byte/Key Helpers -/

theorem regs_eq_of_cs {r r' : MachineRegs} (h : CalleeSavedPreserved r r') :
    regsOwn r' = regsOwn { r' with
      sp := r.sp, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 } :=
  regs_eq_of_fields r'
    { r' with
      sp := r.sp, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 }
    (hsp := h.sp_eq) (h19 := h.x19_eq) (h20 := h.x20_eq) (h21 := h.x21_eq)
    (h22 := h.x22_eq) (h23 := h.x23_eq) (h24 := h.x24_eq) (h25 := h.x25_eq)
    (h26 := h.x26_eq) (h27 := h.x27_eq) (h28 := h.x28_eq) (h29 := h.x29_eq)

theorem regs_eq_of_cs_x1 {r r' : MachineRegs} (h : CalleeSavedPreserved r r')
    {v1 : BitVec 64} (h1 : r'.x1 = v1) :
    regsOwn r' = regsOwn { r' with
      sp := r.sp, x1 := v1, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 } :=
  regs_eq_of_fields r'
    { r' with
      sp := r.sp, x1 := v1, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
      x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
      x28 := r.x28, x29 := r.x29 }
    (hsp := h.sp_eq) (h1 := h1) (h19 := h.x19_eq) (h20 := h.x20_eq) (h21 := h.x21_eq)
    (h22 := h.x22_eq) (h23 := h.x23_eq) (h24 := h.x24_eq) (h25 := h.x25_eq)
    (h26 := h.x26_eq) (h27 := h.x27_eq) (h28 := h.x28_eq) (h29 := h.x29_eq)

macro "b02_rw_cs " rPre:ident hcs:ident : tactic =>
  `(tactic| (rw [regs_eq_of_cs $hcs]; dsimp only [$rPre:ident]))

macro "b02_rw_cs_x1 " rPre:ident hcs:ident h1:ident : tactic =>
  `(tactic| (rw [regs_eq_of_cs_x1 $hcs $h1]; dsimp only [$rPre:ident]))

theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
theorem readSlice_leBytes32_pair (a b : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := rfl
theorem word32_leBytes32_pair_0 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by simp
theorem word32_leBytes32_pair_4 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by simp
theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega
theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
theorem trunc8_zext64_32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 8 = w.truncate 8 := by ext i hi; simp [BitVec.truncate]
theorem add_1c80_sub_50 (a : BitVec 64) : (a + 0x1c80#64) - 0x50#64 = a + 0x1c30#64 := by bv_omega
theorem add_1c80_sub_30 (a : BitVec 64) : (a + 0x1c80#64) - 0x30#64 = a + 0x1c50#64 := by bv_omega

theorem split32_qpair (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs =
      (ptsToU128 p d (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128_dq p d (n := 16) h,
    split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]

theorem split32_8_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU128 (p + 8#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 24) hl, split_ptsTo_word128 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 16).drop 8).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_append_len (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (h1 : bs1.length = n) (hsum : n + bs2.length ≤ 2 ^ 64) :
    (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rw [h1] at j; exact j

theorem ptsToU32_pair_eq (addr : BitVec 64) (w0 w1 : BitVec 32) :
    (ptsToU32 addr .full w0 ∗ ptsToU32 (addr + 4#64) .full w1) =
      ptsTo addr .full (leBytes32 w0 ++ leBytes32 w1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1)
    (by simp [leBytes32])).symm

theorem b02_split_raw32_1_30_1 (p : BitVec 64) (x0 x31 : BitVec 8) {mid30 : List (BitVec 8)}
    (hl30 : mid30.length = 30) :
    ptsTo p .full ([x0] ++ mid30 ++ [x31]) =
      (ptsToU8 p .full x0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full x31) := by
  dsimp only [ptsToU8]
  have a1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [x0]) (bs2 := mid30 ++ [x31]) (by simp [hl30])
  have a2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid30) (bs2 := [x31]) (by simp [hl30])
  rw [show BitVec.ofNat 64 ([x0] : List (BitVec 8)).length = 1#64 from rfl] at a1
  rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
    show (p + 1#64) + 30#64 = p + 31#64 by bv_omega] at a2
  rw [List.append_assoc, a1, a2]

theorem b02_join_clamped_32 (p : BitVec 64) (b0 b31 : BitVec 8) {raw mid30 : List (BitVec 8)}
    {v0 v31 : BitVec 8} (hl30 : mid30.length = 30)
    (hcl : clampScalarBytes raw = [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8])
    (hv0 : v0 = b0 &&& 0xf8#8 := by
      ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (hv31 : v31 = (b31 &&& 0x7f#8) ||| 0x40#8 := by
      ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp) :
    (ptsToU8 p .full v0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full v31) ⊢
    ptsTo p .full (clampScalarBytes raw) := by
  rw [hv0, hv31, hcl]
  exact Entails.of_eq (b02_split_raw32_1_30_1 p (b0 &&& 0xf8#8) ((b31 &&& 0x7f#8) ||| 0x40#8) hl30).symm

theorem b02_fold_pk_wwq (p : BitVec 64) (dq : Dfrac) (pk : PublicKey) (hb : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsToU64 p dq (word64OfBytesLE pk.bytes.toList 0) ∗
     ptsToU64 (p + 8#64) dq (word64OfBytesLE (pk.bytes.toList.drop 8) 0) ∗
     ptsToU128 (p + 16#64) dq (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) ⊢
    PublicKeyAt p dq pk := by
  rw [publicKeyAt_as_wwq, pure_eq_emp hb, emp_sepConj]; exact Entails.rfl

theorem fold_initKeyPairFromRaw32 (p : BitVec 64) {raw : List (BitVec 8)}
    (h32 : raw.length = 32) (hp : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw)) ∗
      ptsTo (p + 32#64) .full (clampScalarBytes raw)) ⊢
    KeyPairAt p .full (initKeyPairFromRaw32 raw h32) := by
  have hc := clampScalar_toList_eq h32
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, initKeyPairFromRaw32]
  rw [pure_eq_emp hp, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, hc]; exact Entails.rfl

theorem b02_split_ptsTo_15f8 (spF : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo (spF + 0x15f8#64) .full bs =
      (ptsToU64 (spF + 0x15f8#64) .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (spF + 0x1600#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (spF + 0x1608#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (spF + 0x1610#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
        ptsToU64 (spF + 0x1618#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ptsTo_40_5x64 (spF + 0x15f8#64) hl

theorem b02_bupd_poll48_5x64 (p : BitVec 64) {w0 : BitVec 64} {bs : List (BitVec 8)}
    (hl40 : bs.length = 40) :
    (ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
      ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 24) 0) ∗
      ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs.drop 32) 0)) ⊢
    |==> ptsToUninit p 48 := by
  have hs := (split_ptsTo_40_5x64 (p + 8#64) hl40).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
  have h := bupd_pair (bupd_u64 p (v := w0)) (bupd_pts (p + 8#64) hl40)
  have hm := ptsToUninit_split_segs p 48 [8, 40]
  simp only [UninitSegments] at hm
  refine Entails.trans ?_ (Entails.trans h (bupd_mono (by rw [hm]; exact Entails.rfl)))
  rw [← hs]; exact Entails.rfl

theorem b02_frame_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (hf_le : 7392 ≤ sp0.toNat) :
    let spF := sp0 - 7392#64
    spF.toNat % 16 = 0 ∧ (spF + 0x118#64) ≠ 0#64 ∧ (spF + 0x118#64).toNat % 8 = 0 ∧
    (spF + 0xfd0#64).toNat % 8 = 0 ∧ (spF + 0xfd0#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x15f0#64).toNat % 8 = 0 ∧ (spF + 0x15f0#64).toNat + 344 ≤ 2 ^ 64 ∧
    (spF + 0x15f0#64).toNat + 48 ≤ 2 ^ 64 ∧ (spF + 0x1c30#64).toNat + 32 ≤ 2 ^ 64 ∧
    (spF + 0x1c50#64).toNat + 24 ≤ 2 ^ 64 := by
  dsimp only
  exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

theorem b02_reaches_with_maxLogSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (subAtom : CodeAtom) (startOff : Nat) {ctx P R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hperm : P ⊢ ctx ∗ R := by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit pc
      (ctx ∗ ptsToU64
        ((shiftAtomPl pl bug02InitiateAtom.id subAtom.id startOff).symAddr
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER") .discarded 0#64 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_pers_extract hlog ?_)
  dsimp only [MaxLogOffCtx, LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym]
  exact hk

end BugInjection.Proofs.Computational.Bug02.InitiateKit
