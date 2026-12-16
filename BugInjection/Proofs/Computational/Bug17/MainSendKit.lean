/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Bug17.Carve
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Cli.ParseAlloc

/-!
# Shared Sub-Windows, Tactics, & Combinators for `Bug17.MainSend` (`Bug17.MainSendKit`)

Carves `bug17MainAtom` (`4176` B) into 16 compact zero-hex `carveSubAtom` windows (`8`–`300` B),
and provides sub-window entry/exit/call lifting, `UninitSegments` split/merge macros, batch `|==>`
forget combinators, `StoresOwn` SIMD packing/unpacking (`StoresSimd`), and `Bug17MainDeps`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug17.MainSendKit

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk CodeAtomLoaded RODataAtomLoaded
  Reaches emp regsOwn ptsTo ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_elim
  sepImp_intro pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicLocationAt)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (panicLocationAt_of_roAtoms)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliCallVal CliCallOwn StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval cliRunSpec cliRunAtom)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (RustVecU8Buf)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  addressAtom cliAddressSpec dirHdrBytes empty_storesOwn_of_hdrs
  DirHeapOwn dirOwn_to_hdrBytes dirOwn_of_hdrBytes
)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn cliAddressOwn_of_words)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_veneerAt_self
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Generated.Cli (
  cst8Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom cst16_off80Atom
  cst16_off90Atom lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_97Atom
)
open BugInjection.Proofs.Computational.Bug17.Carve (
  bug17Pl bug17FullPlacement bug17MainAtom bug17PanicStrAtom bug17PanicLocAtom bug17CliSrcStrAtom
)

/-! ## 1. Compact Shorthands, Dependencies, & Stack Budgets -/

abbrev p64 (p v : BitVec 64) : SepProp := ptsTo p .full (leBytes64 v)
abbrev p64x2 (p v0 v1 : BitVec 64) : SepProp := ptsTo p .full (leBytes64 v0 ++ leBytes64 v1)
abbrev p128 (p : BitVec 64) (v : BitVec 128) : SepProp := ptsTo p .full (leBytes128 v)
abbrev p128x2 (p : BitVec 64) (v0 v1 : BitVec 128) : SepProp :=
  ptsTo p .full (leBytes128 v0 ++ leBytes128 v1)
abbrev pu (p : BitVec 64) (n : Nat) : SepProp := ptsToUninit p n
abbrev b17MainPC : BitVec 64 := bug17Pl.atomAddr bug17MainAtom.id
abbrev SEND_TAG : BitVec 64 := 0x8000000000000002#64

abbrev l17A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_17Atom
abbrev l46A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_46Atom
abbrev l47A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_47Atom
abbrev l48A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_48Atom
abbrev l49A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_49Atom
abbrev l51A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_51Atom
abbrev l53A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_53Atom
abbrev l97A : ObjDataAtom := lanon_003f00a79e91920624d59726495b7b90_97Atom

/-- Total stack budget required at entry to `Bug17` mutated `main`. -/
@[expose] def bug17MainStackNeed {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit bug17Pl) (runStack : Nat) : Nat :=
  1264 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + runStack

/-- Remaining stack below `spF = rb0.sp - 1264#64` inside mutated `Bug17` `main`. -/
@[expose] def bug17MainStackRem {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit bug17Pl) (runStack : Nat) : Nat :=
  16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed + runStack

/-- Callee dependency bundle for `Bug17` `MainSend` (no ML-KEM or clean `mainAtom`). -/
structure Bug17MainDeps (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit bug17Pl)
    (runDom : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → Prop)
    (runEval : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (runPhys runSlots : Nat → Nat) (runStack : Nat) (abortEnv : SepProp) : Prop where
  codeMain : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl
  runtime : RuntimeSatisfiesModule bug17Pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx bug17Pl
  mallocCtx : ctx ⊢ m.Ctx
  memcpyCtx : ctx ⊢ CodeAtomLoaded memcpyAtom bug17Pl
  ioCtx : ctx ⊢ IoLoadedCtx bug17Pl
  mainDataCtx : ctx ⊢ CliMainDataCtx bug17Pl
  parseCtx : ctx ⊢ CliParseLoadedCtx bug17Pl
  panicStrRo : ctx ⊢ RODataAtomLoaded bug17PanicStrAtom bug17Pl
  panicLocRo : ctx ⊢ RODataAtomLoaded bug17PanicLocAtom bug17Pl
  cliSrcStrRo : ctx ⊢ RODataAtomLoaded bug17CliSrcStrAtom bug17Pl
  address_ok : ∀ sretPtr strPtr dq bs pa sa,
    AbiCallOk onExit (bug17Pl.atomAddr addressAtom.id) ctx
      (cliAddressSpec m sretPtr strPtr dq bs pa sa)
  run_ok : ∀ sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape ent c st inp tp pa sa,
    AbiCallOk onExit (bug17Pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m runDom runEval runPhys runSlots runStack abortEnv
        sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape ent c st inp tp pa sa)

theorem spF_props_1264 {onExit : ProcessOutcome → Prop}
    (m : MallocngIface onExit bug17Pl) (rstk : Nat) {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hbnd : bug17MainStackNeed m rstk ≤ sp.toNat) :
    (sp - 1264#64).toNat = sp.toNat - 1264 ∧ (sp - 1264#64).toNat % 16 = 0 ∧
    16384 ≤ (sp - 1264#64).toNat ∧ sp - 1264#64 ≠ 0#64 ∧ (sp - 1264#64).toNat + 1168 < 2 ^ 64 := by
  dsimp only [bug17MainStackNeed] at hbnd
  have hle : (1264#64 : BitVec 64) ≤ sp := by rw [BitVec.le_def]; change 1264 ≤ sp.toNat; omega
  have hsub : (sp - 1264#64).toNat = sp.toNat - 1264 := by rw [BitVec.toNat_sub_of_le hle]; rfl
  refine ⟨hsub, by omega, by omega, ?_, by have := sp.isLt; omega⟩
  intro hz; have := congrArg BitVec.toNat hz; rw [hsub] at this; change _ = 0 at this; omega

theorem spF1264_off_props {spF : BitVec 64} (off len : Nat)
    (hal : spF.toNat % 16 = 0) (hge : 16384 ≤ spF.toNat) (hbnd : spF.toNat + 1168 < 2 ^ 64)
    (h8 : off % 8 = 0 := by decide) (hrng : off + len ≤ 1168 := by decide) :
    spF + BitVec.ofNat 64 off ≠ 0#64 ∧ (spF + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hadd : (spF + BitVec.ofNat 64 off).toNat = spF.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by omega, by omega⟩
  intro hz; have := congrArg BitVec.toNat hz; rw [hadd] at this; change _ = 0 at this; omega

/-! ## 2. Zero-Hex Carved Sub-Windows of `bug17MainAtom` -/

local macro "def_b17_win " nm:ident okNm:ident off:num len:num : command =>
  `(@[expose] def $nm : CodeAtom := carveSubAtom bug17MainAtom "__b17_main" $off $len
    theorem $okNm : checkSubCodeAtom bug17MainAtom $nm $off = true := by rfl_kernel)

def_b17_win b17Win0000 b17Win0000_ok 0x0000 0x0c0
def_b17_win b17Win00c0 b17Win00c0_ok 0x00c0 0x0ac
def_b17_win b17Win02d8 b17Win02d8_ok 0x02d8 0x03c
def_b17_win b17Win0358 b17Win0358_ok 0x0358 0x034
def_b17_win b17Win0524 b17Win0524_ok 0x0524 0x01c
def_b17_win b17Win0540 b17Win0540_ok 0x0540 0x064
def_b17_win b17Win05a4 b17Win05a4_ok 0x05a4 0x050
def_b17_win b17Win064c b17Win064c_ok 0x064c 0x12c
def_b17_win b17Win0778 b17Win0778_ok 0x0778 0x110
def_b17_win b17Win0888 b17Win0888_ok 0x0888 0x0b8
def_b17_win b17Win0940 b17Win0940_ok 0x0940 0x06c
def_b17_win b17Win0a3c b17Win0a3c_ok 0x0a3c 0x074
def_b17_win b17Win0ab0 b17Win0ab0_ok 0x0ab0 0x008
def_b17_win b17Win0c30 b17Win0c30_ok 0x0c30 0x008
def_b17_win b17Win0f50 b17Win0f50_ok 0x0f50 0x034
def_b17_win b17Win0fe0 b17Win0fe0_ok 0x0fe0 0x064

/-! ## 3. Sub-Window Entry, Exit, Callee Lifting, & `ccmp` Step -/

theorem b17_veneer_none (subAtom : CodeAtom) (startOff off : Nat) :
    (shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff).veneerAt subAtom.id off = none := by
  rw [shiftAtomPl_veneerAt_self]; rfl

theorem b17_sub_pc_eq (subAtom : CodeAtom) (startOff : Nat) (locOff targetOff : BitVec 64)
    (h : BitVec.ofNat 64 startOff + locOff = targetOff := by decide) :
    (shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff).atomAddr subAtom.id + locOff =
      b17MainPC + targetOff := by
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, h]

theorem liftB17SymOk' {onExit : ProcessOutcome → Prop} {ctx ctx' : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (hmono : ctx' ⊢ ctx) (h : AbiCallOk onExit (bug17Pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff) ∗ ctx') spec := by
  rw [shiftAtomPl_symAddr_apply]
  exact AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_right _ _) hmono) h

theorem liftB17SymOk {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (bug17Pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftB17SymOk' subAtom startOff Entails.rfl h

theorem liftB17AtomOk' {onExit : ProcessOutcome → Prop} {ctx ctx' : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (hmono : ctx' ⊢ ctx) (h : AbiCallOk onExit (bug17Pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff) ∗ ctx') spec := by
  rw [shiftAtomPl_atomAddr_ne bug17Pl bug17MainAtom.id subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_right _ _) hmono) h

theorem liftB17AtomOk {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (bug17Pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftB17AtomOk' subAtom startOff Entails.rfl h hne

theorem reaches_with_b17Sub {onExit : ProcessOutcome → Prop}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl)
    (hok : checkSubCodeAtom bug17MainAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff) (ctxSub ∗ rest) post) :
    Reaches onExit (b17MainPC + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub := Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : b17MainPC + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub, b17MainPC]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _))

theorem reaches_with_b17Sub_entry {onExit : ProcessOutcome → Prop}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl bug17Pl bug17MainAtom.id b17Win0000.id 0
      let ctxSub := CodeAtomLoaded b17Win0000 plSub ∗ ctx
      ∀ [SepPersistent ctxSub], (ctxSub ⊢ CodeAtomLoaded b17Win0000 plSub) →
        Reaches onExit (plSub.atomAddr b17Win0000.id + 0#64) (ctxSub ∗ rest) post) :
    Reaches onExit b17MainPC P post := by
  rw [show b17MainPC = b17MainPC + 0#64 from (BitVec.add_zero _).symm]
  exact reaches_with_b17Sub b17Win0000 0 0 hcode b17Win0000_ok rfl hperm hk

theorem exit_b17Sub {onExit : ProcessOutcome → Prop} (subAtom : CodeAtom) (startOff : Nat)
    {P Q : SepProp} {post : BitVec 64 → SepProp} {pcSub : BitVec 64}
    (targetOff : BitVec 64) (hpc : pcSub = b17MainPC + targetOff)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl bug17Pl bug17MainAtom.id subAtom.id startOff) ∗ Q :=
      by sep_frame; exact Entails.rfl)
    (hk : Reaches onExit (b17MainPC + targetOff) Q post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (sepConj_elim_right _ _)) hk

macro "b17_enter " w:ident "," s:term "," l:term "," hcode:term "," hok:term : tactic =>
  `(tactic| refine reaches_with_b17Sub $w $s $l $hcode $hok (by decide)
      (by sep_frame; exact Entails.rfl) fun _ => ?_)

macro "b17_exit " w:ident "," s:term "," targetOff:term : tactic =>
  `(tactic| refine exit_b17Sub $w $s $targetOff
      (by (try simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]); exact b17_sub_pc_eq $w $s _ $targetOff (by decide))
      (by sep_frame; exact Entails.rfl) ?_)

macro "b17_call " w:ident "," s:term "," locOff:term "," callee:term : tactic =>
  `(tactic| (have := b17_veneer_none $w $s $locOff; sym_call (liftB17SymOk $w $s $callee)))

syntax "b17_subst " ident* : tactic
macro_rules
  | `(tactic| b17_subst) => `(tactic| rfl)
  | `(tactic| b17_subst $h:ident $hs:ident*) => `(tactic| (subst $h; b17_subst $hs*))

macro "b17_regs " rb:ident "," upd:term "," "[" hs:ident* "]" : tactic =>
  `(tactic| (let rb_in : MachineRegs := $upd
             have hrb_eq : $rb = rb_in := by
               cases ($rb : MachineRegs); dsimp only [rb_in] at $hs* ⊢; (b17_subst $hs*)
             rw [show regsOwn $rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq))

theorem step_bug17_ccmp_44 {onExit : ProcessOutcome → Prop}
    {P R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ CodeAtomLoaded b17Win0000 (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0000.id 0) ∗
      regsOwn rb ∗ R := by sep_frame; exact Entails.rfl)
    (hcont : Reaches onExit
      ((shiftAtomPl bug17Pl bug17MainAtom.id b17Win0000.id 0).atomAddr b17Win0000.id + 0x48#64)
      (CodeAtomLoaded b17Win0000 (shiftAtomPl bug17Pl bug17MainAtom.id b17Win0000.id 0) ∗
        regsOwn { rb with pstate :=
          (AtomSep.evalCondComparePure
            ((shiftAtomPl bug17Pl bug17MainAtom.id b17Win0000.id 0).atomAddr b17Win0000.id + 0x44#64)
            .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate } ∗ R) post) :
    Reaches onExit
      ((shiftAtomPl bug17Pl bug17MainAtom.id b17Win0000.id 0).atomAddr b17Win0000.id + 0x44#64)
      P post := by
  refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl bug17Pl bug17MainAtom.id b17Win0000.id 0
  let pc := plSub.atomAddr b17Win0000.id + 0x44#64
  have hw := AtomSep.ObjLink.codeAtomLoaded_word_noReloc (atom := b17Win0000) (pl := plSub) (off := 0x44)
    (by atom_decide) (by atom_decide) (by atom_decide) (by atom_decide)
  have hpure : (CodeAtomLoaded b17Win0000 plSub ∗ regsOwn rb ∗ R) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode_at : CodeAtomLoaded b17Win0000 plSub ⊢ AtomSep.codeAt pc (leBytes32 0xfa480282#32) := by
    have h := Entails.trans hw (sepConj_elim_right _ _)
    rwa [show word32OfBytesLE b17Win0000.bytes 0x44 = 0xfa480282#32 by rfl_kernel] at h
  refine Reaches.assert_pure hpure fun halign => ?_
  have hrb_eq :
      (AtomSep.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2 =
      { rb with pstate :=
        (AtomSep.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate } := by
    dsimp only [AtomSep.evalCondComparePure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, MachineRegs.setPState]
    split <;> cases rb <;> rfl
  have hdec : Arm64.decode 0xfa480282#32 =
      some (.condCompareReg .W64 true (.gpr 20#5) (.gpr 8#5) 2#4 .EQ) := by decide
  have hpc_eq :
      (AtomSep.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).1 =
      plSub.atomAddr b17Win0000.id + 0x48#64 := by
    dsimp only [AtomSep.evalCondComparePure, pc]; split <;> (rw [BitVec.add_assoc]; rfl)
  refine Reaches.step_pure_in_ctx hcode_at halign hdec (by dsimp only [AtomSep.evalPureInstr?]) ?_
  rw [hpc_eq, hrb_eq]; exact hcont

theorem bug17_ccmp_44_pstate (pc : BitVec 64) (rb : MachineRegs)
    (hx20 : rb.x20 = 32#64) (hx8 : rb.x8 = 0x7ffffffffffffff8#64)
    (hpst : rb.pstate = AtomSep.subPState 0#64 0#64) :
    (AtomSep.evalCondComparePure pc .W64 true false (.gpr 20#5) 0#64 (.gpr 8#5) 2#4 .EQ rb).2.pstate =
      { n := true, z := false, c := false, v := false } := by
  dsimp only [AtomSep.evalCondComparePure, Arm64.ConditionHolds, AtomSep.applyOptPState,
    MachineRegs.setPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    Arm64.Reg.fromZRBits]
  simp only [BitVec.toNat_ofNat]; rw [hx20, hx8, hpst]
  have hz : (AtomSep.subPState 0#64 0#64).z = true := by decide
  have hres : (AtomSep.evalAddSubNoCarry RegWidth.W64 AddSubOp.SUBS 32#64 0x7ffffffffffffff8#64).2 =
      some { n := true, z := false, c := false, v := false } := by decide
  simp only [hz, ↓reduceIte, Bool.false_eq_true, hres]

/-! ## 4. `UninitSegments` Split/Merge & Batch `|==>` Forget Combinators -/

theorem ptsToUninit_split_segs (p : BitVec 64) (n : Nat) (segs : List Nat)
    (hsum : listNatSum segs = n := by decide) (hbd : n ≤ 2 ^ 64 := by decide) :
    pu p n = UninitSegments p segs := by
  subst hsum; exact ptsToUninit_eq_segments segs p hbd

macro "b17_split_uninit " p:term "," n:term "," segs:term : tactic =>
  `(tactic| (have hsp := ptsToUninit_split_segs $p $n $segs
             simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hsp
             sep_rw [Entails.of_eq hsp]; clear hsp))

macro "b17_merge_uninit " p:term "," n:term "," segs:term : tactic =>
  `(tactic| (have hmg := (ptsToUninit_split_segs $p $n $segs).symm
             simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp] at hmg
             sep_rw [Entails.of_eq hmg]; clear hmg))

theorem bupd_pts4 (p : BitVec 64) {v : BitVec 32} :
    ptsTo p .full (leBytes32 v) ⊢ |==> pu p 4 := ptsTo_uninit_of_full p (leBytes32 v)
theorem bupd_pts8 (p : BitVec 64) {v : BitVec 64} :
    p64 p v ⊢ |==> pu p 8 := ptsTo_uninit_of_full p (leBytes64 v)
theorem bupd_pts16 (p : BitVec 64) {v0 v1 : BitVec 64} :
    p64x2 p v0 v1 ⊢ |==> pu p 16 := ptsTo_uninit_of_full p (leBytes64 v0 ++ leBytes64 v1)

theorem bupd_pair {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) := Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj C D)

syntax "b17_forget_chain " "[" term,+ "]" : term
macro_rules
  | `(b17_forget_chain [$h]) => `($h)
  | `(b17_forget_chain [$h, $hs,*]) => `(bupd_pair $h (b17_forget_chain [$hs,*]))

macro "b17_forget " "[" hs:term,+ "]" : tactic =>
  `(tactic| sep_rw [b17_forget_chain [$hs,*]])

/-! ## 5. General `Reaches` & `.rodata` Helpers -/

theorem ctx_dup {ctx A B : SepProp} [SepPersistent ctx] (hA : ctx ⊢ A) (hB : ctx ⊢ B) :
    ctx ⊢ A ∗ B := by
  conv => lhs; rw [pers_dup (P := ctx)]
  exact sepConj_mono hA hB

theorem b17_add_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P ctx Ro Tail : SepProp} [SepPersistent ctx] {Q : Prop} {post : BitVec 64 → SepProp}
    (hp : ctx ⊢ ⌜Q⌝) (hro : ctx ⊢ Ro)
    (hperm : P ⊢ ctx ∗ Tail := by sep_frame; exact Entails.rfl)
    (hcont : Q → Reaches onExit pc (ctx ∗ Ro ∗ Tail) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (P' := ⌜Q⌝ ∗ (ctx ∗ Ro ∗ Tail))
    (Entails.trans hperm (Entails.trans (sepConj_mono_left _ (ctx_dup hp (ctx_dup Entails.rfl hro)))
      (by sep_perm))) (Reaches.pure_left hcont)

theorem b17_add_exists {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P ctx Tail : SepProp} [SepPersistent ctx] {α : Type} {F : α → SepProp}
    {post : BitVec 64 → SepProp} (h : ctx ⊢ ∃ₛ x : α, F x)
    (hperm : P ⊢ ctx ∗ Tail := by sep_frame; exact Entails.rfl)
    (hcont : ∀ x, Reaches onExit pc (ctx ∗ F x ∗ Tail) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (P' := ∃ₛ x : α, ctx ∗ F x ∗ Tail) ?_ (Reaches.exists_left hcont)
  refine Entails.trans hperm (Entails.trans (sepConj_mono_left _ (ctx_dup Entails.rfl h)) ?_)
  simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  exact AtomSep.sepExists_mono fun _ => by sep_perm

theorem b17_dup_from_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P ctx A Tail : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (h : ctx ⊢ A) (hperm : P ⊢ ctx ∗ Tail := by sep_frame; exact Entails.rfl)
    (hcont : Reaches onExit pc (ctx ∗ A ∗ Tail) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (Entails.trans
    (sepConj_mono_left _ (ctx_dup Entails.rfl h)) (by sep_perm))) hcont

theorem ctx_pure_and {ctx : SepProp} [SepPersistent ctx] {P Q : Prop}
    (hP : ctx ⊢ ⌜P⌝) (hQ : ctx ⊢ ⌜Q⌝) : ctx ⊢ ⌜P ∧ Q⌝ :=
  Entails.trans (ctx_dup hP hQ)
    (pure_sepConj_elim_left fun hp => AtomSep.pure_elim fun hq => AtomSep.pure_intro ⟨hp, hq⟩)

theorem rodata_cst16 {ctx : SepProp} (atom : ObjDataAtom)
    (hctx : ctx ⊢ RODataAtomLoaded atom bug17Pl)
    (hal16 : Nat.max atom.align 1 = 16 := by decide) (hsz16 : atom.size = 16 := by decide)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    (ctx ⊢ ⌜(bug17Pl.atomAddr atom.id).toNat % 16 = 0 ∧ (bug17Pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ ptsTo (bug17Pl.atomAddr atom.id) .discarded atom.bytes) := by
  refine ⟨Entails.trans hctx (Entails.trans (roDataAtomLoaded_bounds atom bug17Pl) ?_),
    Entails.trans hctx (roDataAtomLoaded_noRelocs hnorel hlen)⟩
  rw [hal16, hsz16]
  exact AtomSep.pure_elim fun ⟨ha, hb⟩ => AtomSep.pure_intro ⟨ha, by omega⟩

theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

theorem lsl48_cap {n : Nat} (hn : 48 * n < 2 ^ 63) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = 3 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_shiftLeft, h2, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

@[expose] def bug17CliSrcFileBytes : List (BitVec 8) := bug17CliSrcStrAtom.bytes.take 14

theorem panicLocationAt_of_bug17Loc {ctx : SepProp} [SepPersistent ctx]
    (hloc : ctx ⊢ RODataAtomLoaded bug17PanicLocAtom bug17Pl)
    (hfile : ctx ⊢ RODataAtomLoaded bug17CliSrcStrAtom bug17Pl) :
    ctx ⊢ PanicLocationAt (bug17Pl.atomAddr bug17PanicLocAtom.id) bug17CliSrcFileBytes 104#32 17#32 :=
  panicLocationAt_of_roAtoms bug17PanicLocAtom bug17CliSrcStrAtom 14 104#32 17#32
    hloc hfile (by decide) (by decide)

/-! ## 6. `Stores::open()`, `CliCallOwn`, `VecHeapOwn`/`RustVecU8Buf` Borrows, & `StoresSimd` -/

private theorem join_dirHdr40 (p pp : BitVec 64) (plen : Nat) :
    (p64 p 0#64 ∗ p64 (p + 8#64) 8#64 ∗ p64 (p + 16#64) 0#64 ∗
      p64 (p + 24#64) pp ∗ p64 (p + 32#64) (BitVec.ofNat 64 plen)) =
    ptsTo p .full (dirHdrBytes 0 8#64 0 pp plen) := by
  dsimp only [dirHdrBytes, p64]
  rw [ptsTo_append (by change 32 + 8 ≤ 2 ^ 64; decide), ptsTo_append (by change 24 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 16 + 8 ≤ 2 ^ 64; decide), ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64).length = 16#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64).length = 24#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64 ++ leBytes64 pp).length = 32#64 from rfl]
  simp only [sepConj_assoc]

private theorem split_simd_cst16 (q : BitVec 64) (bs : List (BitVec 8)) (plen : Nat)
    (heq : leBytes128 (word128OfBytesLE bs 0) = leBytes64 (BitVec.ofNat 64 plen) ++ leBytes64 0#64 := by decide) :
    p128 q (word128OfBytesLE bs 0) = (p64 q (BitVec.ofNat 64 plen) ∗ p64 (q + 8#64) 0#64) := by
  dsimp only [p128, p64]; rw [heq, ← ptsToU64_pair_eq]; rfl

theorem pack_empty_stores_at_320 (block : BitVec 64 → Nat → SepProp)
    {spF : BitVec 64} (hst320 : (spF + 0x320#64).toNat + 320 ≤ 2 ^ 64) :
    (p64 (spF + 0x320#64) 0#64 ∗ p64 (spF + 0x328#64) 8#64 ∗ p64 (spF + 0x330#64) 0#64 ∗
      p64 (spF + 0x338#64) 1#64 ∗ p64 (spF + 0x340#64) 0#64 ∗ p64 (spF + 0x348#64) 0#64 ∗
      p64 (spF + 0x350#64) 8#64 ∗ p64 (spF + 0x358#64) 0#64 ∗ p64 (spF + 0x360#64) (bug17Pl.atomAddr l51A.id) ∗
      ptsTo (spF + 0x368#64) .full cst16_off40Atom.bytes ∗ p64 (spF + 0x378#64) 8#64 ∗
      p64 (spF + 0x380#64) 0#64 ∗ p64 (spF + 0x388#64) (bug17Pl.atomAddr l46A.id) ∗
      ptsTo (spF + 0x390#64) .full cst16_off50Atom.bytes ∗ p64 (spF + 0x3a0#64) 8#64 ∗
      p64 (spF + 0x3a8#64) 0#64 ∗ p64 (spF + 0x3b0#64) (bug17Pl.atomAddr l48A.id) ∗
      ptsTo (spF + 0x3b8#64) .full cst16_off60Atom.bytes ∗ p64 (spF + 0x3c8#64) 8#64 ∗
      p64 (spF + 0x3d0#64) 0#64 ∗ p64 (spF + 0x3d8#64) (bug17Pl.atomAddr l49A.id) ∗
      ptsTo (spF + 0x3e0#64) .full cst16_off70Atom.bytes ∗ p64 (spF + 0x3f0#64) 8#64 ∗
      p64 (spF + 0x3f8#64) 0#64 ∗ p64 (spF + 0x400#64) (bug17Pl.atomAddr l47A.id) ∗
      ptsTo ((spF + 0x320#64) + 0xe8#64) .full cst16_off80Atom.bytes ∗
      p64 (spF + 0x418#64) 8#64 ∗ p64 (spF + 0x420#64) 0#64 ∗ p64 (spF + 0x428#64) (bug17Pl.atomAddr cst8Atom.id) ∗
      p128 (spF + 0x430#64) (word128OfBytesLE cst16_off90Atom.bytes 0) ∗
      p64 (spF + 0x440#64) 8#64 ∗ p64 (spF + 0x448#64) 0#64 ∗ p64 (spF + 0x450#64) (bug17Pl.atomAddr l53A.id) ∗
      p64 (spF + 0x458#64) 6#64) ⊢ StoresOwn bug17Pl block (spF + 0x320#64) .full {} := by
  have hd : ∀ (off p8 p16 p24 p32 pp : BitVec 64) (plen : Nat) (R : SepProp),
      (spF + off) + 8#64 = spF + p8 → (spF + off) + 16#64 = spF + p16 →
      (spF + off) + 24#64 = spF + p24 → (spF + off) + 32#64 = spF + p32 →
      (p64 (spF + off) 0#64 ∗ p64 (spF + p8) 8#64 ∗ p64 (spF + p16) 0#64 ∗
        p64 (spF + p24) pp ∗ p64 (spF + p32) (BitVec.ofNat 64 plen) ∗ R) =
      (ptsTo (spF + off) .full (dirHdrBytes 0 8#64 0 pp plen) ∗ R) :=
    fun _ _ _ _ _ _ _ _ h8 h16 h24 h32 => by
      rw [← h8, ← h16, ← h24, ← h32, ← join_dirHdr40]; simp only [sepConj_assoc]
  have hc : ∀ (q : BitVec 64) (bs : List (BitVec 8)) (plen : Nat),
      (bs = leBytes64 (BitVec.ofNat 64 plen) ++ leBytes64 0#64) →
      ptsTo q .full bs = (p64 q (BitVec.ofNat 64 plen) ∗ p64 (q + 8#64) 0#64) :=
    fun q bs plen h => by dsimp only [p64]; rw [h, ← ptsToU64_pair_eq]; rfl
  rw [hc (spF + 0x368#64) cst16_off40Atom.bytes 10 (by decide),
      hc (spF + 0x390#64) cst16_off50Atom.bytes 15 (by decide),
      hc (spF + 0x3b8#64) cst16_off60Atom.bytes 23 (by decide),
      hc (spF + 0x3e0#64) cst16_off70Atom.bytes 26 (by decide),
      hc ((spF + 0x320#64) + 0xe8#64) cst16_off80Atom.bytes 17 (by decide),
      split_simd_cst16 (spF + 0x430#64) cst16_off90Atom.bytes 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hd 0x320#64 0x328#64 0x330#64 0x338#64 0x340#64 _ 0 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x348#64 0x350#64 0x358#64 0x360#64 0x368#64 _ 10 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x370#64 0x378#64 0x380#64 0x388#64 0x390#64 _ 15 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x398#64 0x3a0#64 0x3a8#64 0x3b0#64 0x3b8#64 _ 23 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x3c0#64 0x3c8#64 0x3d0#64 0x3d8#64 0x3e0#64 _ 26 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x3e8#64 0x3f0#64 0x3f8#64 0x400#64 0x408#64 _ 17 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x410#64 0x418#64 0x420#64 0x428#64 0x430#64 _ 8 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)]
  have hj7 := join_dirHdr40 (spF + 0x438#64) (bug17Pl.atomAddr l53A.id) 6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj7; rw [hj7]
  have he := empty_storesOwn_of_hdrs bug17Pl block hst320
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at he; exact he

theorem pack_send_callOwn_at_88 (block : BitVec 64 → Nat → SepProp)
    {spF namePtr devWord wB0 wB8 : BitVec 64} {nameCap : Nat}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    (hcall56 : (spF + 0x88#64).toNat + 56 ≤ 2 ^ 64) (hdev : devWord.truncate 8 = rDev) :
    (p64x2 (spF + 0x88#64) SEND_TAG (BitVec.ofNat 64 nameCap) ∗
      p64x2 (spF + 0x98#64) namePtr (BitVec.ofNat 64 rName.length) ∗
      p64x2 (spF + 0xa8#64) devWord wB0 ∗ p64 (spF + 0xb8#64) wB8 ∗
      VecHeapOwn block nameCap namePtr rName) ⊢
    CliCallOwn block (spF + 0x88#64) .full (.send rName rDev) := by
  have haddr32 : (spF + 0x90#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  dsimp only [p64x2, p64]
  rw [← ptsToU64_pair_eq (spF + 0x88#64), ← ptsToU64_pair_eq (spF + 0x98#64), ← ptsToU64_pair_eq (spF + 0xa8#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have htail : (ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsTo (spF + 0xb8#64) .full (leBytes64 wB8)) =
      ptsTo ((spF + 0x88#64) + 40#64) .full (leBytes64 wB0 ++ leBytes64 wB8) := by
    have h := ptsToU64_pair_eq (spF + 0xb0#64) wB0 wB8
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
  have haddr_pack := cliAddressOwn_of_words block (ptr := spF + 0x90#64) (name := rName)
    (cap := nameCap) (bufPtr := namePtr) haddr32 hdev
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at haddr_pack
  unfold CliCallOwn; refine Entails.trans ?_ (sepExists_intro _ (leBytes64 wB0 ++ leBytes64 wB8))
  refine pure_sepConj_intro_left ⟨hcall56, rfl⟩ ?_
  rw [show (speTagBaseWord + 2#64 : BitVec 64) = SEND_TAG by decide,
      show (spF + 0x88#64) + 8#64 = spF + 0x90#64 by bv_omega]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (spF + 0x88#64) .full SEND_TAG ∗
    (ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 nameCap) ∗ ptsToU64 (spF + 0x98#64) .full namePtr ∗
      ptsToU64 (spF + 0xa0#64) .full (BitVec.ofNat 64 rName.length) ∗
      ptsToU64 (spF + 0xa8#64) .full devWord ∗ VecHeapOwn block nameCap namePtr rName) ∗
    (ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsTo (spF + 0xb8#64) .full (leBytes64 wB8))) ?_
  rw [htail]; exact sepConj_mono Entails.rfl (sepConj_mono haddr_pack Entails.rfl)

theorem vecHeapOwn_borrow_ptsTo (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    VecHeapOwn block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs ∗
        (ptsTo ptr .full bs -∗ VecHeapOwn block cap ptr bs) := by
  unfold VecHeapOwn; apply pure_sepConj_elim_left; rintro ⟨hle, hc63, hnz, hbnd⟩
  refine pure_sepConj_intro_left (by omega) ?_
  by_cases hc : cap = 0
  · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc; subst hbs; simp only [↓reduceIte, AtomSep.ptsTo_nil, emp_sepConj]
    refine sepImp_intro ?_; rw [sepConj_emp]
    exact pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full bs ∗
      (pu (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ?_
    exact sepConj_mono_right _ (sepImp_intro (pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ (by sep_perm)))

theorem rustVecU8Buf_borrow_ptsTo (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs ∗
        (ptsTo ptr .full bs -∗ RustVecU8Buf block cap ptr bs) := by
  unfold RustVecU8Buf
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]; refine AtomSep.pure_elim fun ⟨hbs, hnz⟩ => ?_; subst hbs
    refine pure_sepConj_intro_left (by have := ptr.isLt; simp; omega) ?_
    rw [AtomSep.ptsTo_nil, emp_sepConj]
    refine sepImp_intro ?_; rw [sepConj_emp]; exact AtomSep.pure_intro ⟨rfl, hnz⟩
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro hp
    refine pure_sepConj_intro_left (by omega) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full bs ∗
      (pu (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ?_
    exact sepConj_mono_right _ (sepImp_intro (pure_sepConj_intro_left hp (by sep_perm)))

/-- 40-byte SIMD representation of one `Dir` header (`2 × 128b + 1 × 64b`). -/
structure DirSimd where
  a : BitVec 128
  b : BitVec 128
  c : BitVec 64

/-- 320-byte SIMD representation of all 8 `Stores` `Dir` headers. -/
structure StoresSimd where
  d0 : DirSimd
  d1 : DirSimd
  d2 : DirSimd
  d3 : DirSimd
  d4 : DirSimd
  d5 : DirSimd
  d6 : DirSimd
  d7 : DirSimd

@[expose] def dirSimdBytes (d : DirSimd) : List (BitVec 8) :=
  leBytes128 d.a ++ leBytes128 d.b ++ leBytes64 d.c

@[simp] theorem dirSimdBytes_length (d : DirSimd) : (dirSimdBytes d).length = 40 := rfl

theorem dirHdrBytes_eq_simd (cap : Nat) (bufPtr : BitVec 64) (len : Nat)
    (pathPtr : BitVec 64) (pathLen : Nat) :
    dirHdrBytes cap bufPtr len pathPtr pathLen =
      dirSimdBytes ⟨bufPtr ++ BitVec.ofNat 64 cap, pathPtr ++ BitVec.ofNat 64 len,
        BitVec.ofNat 64 pathLen⟩ := by
  unfold dirHdrBytes dirSimdBytes
  rw [AtomSep.Pure.leBytes128_append, AtomSep.Pure.leBytes128_append]; simp only [List.append_assoc]

@[expose] def storesSimdBytes (s : StoresSimd) : List (BitVec 8) :=
  dirSimdBytes s.d0 ++ dirSimdBytes s.d1 ++ dirSimdBytes s.d2 ++ dirSimdBytes s.d3 ++
  dirSimdBytes s.d4 ++ dirSimdBytes s.d5 ++ dirSimdBytes s.d6 ++ dirSimdBytes s.d7

@[simp] theorem storesSimdBytes_length (s : StoresSimd) : (storesSimdBytes s).length = 320 := by
  simp [storesSimdBytes]

@[expose] def StoresRelocInv (block : BitVec 64 → Nat → SepProp) (st : StoresState)
    (cap0 : Nat) (buf0 : BitVec 64) (s : StoresSimd) : SepProp :=
  ∃ₛ (c1' c2' c3' c4' c5' c6' c7' : Nat) (p1 p2 p3 p4 p5 p6 p7 : BitVec 64),
    ⌜cap0 < 2 ^ 63 ∧ s.d0 = ⟨buf0 ++ BitVec.ofNat 64 cap0, (1#64 : BitVec 64) ++ BitVec.ofNat 64 st.identityOwn.length, 0#64⟩ ∧
      s.d1 = ⟨p1 ++ BitVec.ofNat 64 c1', bug17Pl.atomAddr l51A.id ++ BitVec.ofNat 64 st.identityPeers.length, 10#64⟩ ∧
      s.d2 = ⟨p2 ++ BitVec.ofNat 64 c2', bug17Pl.atomAddr l46A.id ++ BitVec.ofNat 64 st.signed.length, 15#64⟩ ∧
      s.d3 = ⟨p3 ++ BitVec.ofNat 64 c3', bug17Pl.atomAddr l48A.id ++ BitVec.ofNat 64 st.kyberOneTime.length, 23#64⟩ ∧
      s.d4 = ⟨p4 ++ BitVec.ofNat 64 c4', bug17Pl.atomAddr l49A.id ++ BitVec.ofNat 64 st.kyberLastResort.length, 26#64⟩ ∧
      s.d5 = ⟨p5 ++ BitVec.ofNat 64 c5', bug17Pl.atomAddr l47A.id ++ BitVec.ofNat 64 st.oneTime.length, 17#64⟩ ∧
      s.d6 = ⟨p6 ++ BitVec.ofNat 64 c6', bug17Pl.atomAddr cst8Atom.id ++ BitVec.ofNat 64 st.sessions.length, 8#64⟩ ∧
      s.d7 = ⟨p7 ++ BitVec.ofNat 64 c7', bug17Pl.atomAddr l53A.id ++ BitVec.ofNat 64 st.pubDir.length, 6#64⟩⌝ ∗
    DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗
    DirHeapOwn block c2' p2 st.signed ∗ DirHeapOwn block c3' p3 st.kyberOneTime ∗
    DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
    DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir

private theorem join_8x40_ptsTo (ptr : BitVec 64) {s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 8)}
    (h0 : s0.length = 40) (h1 : s1.length = 40) (h2 : s2.length = 40) (h3 : s3.length = 40)
    (h4 : s4.length = 40) (h5 : s5.length = 40) (h6 : s6.length = 40) (h7 : s7.length = 40) :
    (ptsTo ptr .full s0 ∗ ptsTo (ptr + 40#64) .full s1 ∗ ptsTo (ptr + 80#64) .full s2 ∗
      ptsTo (ptr + 120#64) .full s3 ∗ ptsTo (ptr + 160#64) .full s4 ∗
      ptsTo (ptr + 200#64) .full s5 ∗ ptsTo (ptr + 240#64) .full s6 ∗
      ptsTo (ptr + 280#64) .full s7) =
    ptsTo ptr .full (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) := by
  rw [ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6, h7]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4, h5]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4]),
      ptsTo_append (by simp [h0, h1, h2, h3]),
      ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h0, h1]),
      show BitVec.ofNat 64 s0.length = 40#64 by rw [h0],
      show BitVec.ofNat 64 (s0 ++ s1).length = 80#64 by simp [h0, h1],
      show BitVec.ofNat 64 (s0 ++ s1 ++ s2).length = 120#64 by simp [h0, h1, h2],
      show BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3).length = 160#64 by simp [h0, h1, h2, h3],
      show BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 200#64 by simp [h0, h1, h2, h3, h4],
      show BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = 240#64 by simp [h0, h1, h2, h3, h4, h5],
      show BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length = 280#64 by simp [h0, h1, h2, h3, h4, h5, h6]]
  simp only [sepConj_assoc]

private theorem split_dir40_16_16_8 (p : BitVec 64) (d : DirSimd) :
    ptsTo p .full (dirSimdBytes d) = (p128 p d.a ∗ p128 (p + 16#64) d.b ∗ p64 (p + 32#64) d.c) := by
  unfold dirSimdBytes p128 p64
  rw [ptsTo_append (by simp), ptsTo_append (by simp),
      show BitVec.ofNat 64 (leBytes128 d.a ++ leBytes128 d.b).length = 32#64 from rfl,
      show BitVec.ofNat 64 (leBytes128 d.a).length = 16#64 from rfl]; simp only [sepConj_assoc]

private theorem split_dir40_32_8 (p : BitVec 64) (d : DirSimd) :
    ptsTo p .full (dirSimdBytes d) = (p128x2 p d.a d.b ∗ p64 (p + 32#64) d.c) := by
  unfold dirSimdBytes p128x2 p64
  rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes128 d.a ++ leBytes128 d.b).length = 32#64 from rfl]

theorem storesSimdBytes_split_88 (spF : BitVec 64) (s : StoresSimd) :
    ptsTo (spF + 0x88#64) .full (storesSimdBytes s) =
    (p128 (spF + 0x88#64) s.d0.a ∗ p128 (spF + 0x98#64) s.d0.b ∗ p64 (spF + 0xa8#64) s.d0.c ∗
      p128x2 (spF + 0xb0#64) s.d1.a s.d1.b ∗ p64 (spF + 0xd0#64) s.d1.c ∗
      p128 (spF + 0xd8#64) s.d2.a ∗ p128 (spF + 0xe8#64) s.d2.b ∗ p64 (spF + 0xf8#64) s.d2.c ∗
      p128 (spF + 0x100#64) s.d3.a ∗ p128 (spF + 0x110#64) s.d3.b ∗ p64 (spF + 0x120#64) s.d3.c ∗
      p128x2 (spF + 0x128#64) s.d4.a s.d4.b ∗ p64 (spF + 0x148#64) s.d4.c ∗
      p128 (spF + 0x150#64) s.d5.a ∗ p128 (spF + 0x160#64) s.d5.b ∗ p64 (spF + 0x170#64) s.d5.c ∗
      p128x2 (spF + 0x178#64) s.d6.a s.d6.b ∗ p64 (spF + 0x198#64) s.d6.c ∗
      p128x2 (spF + 0x1a0#64) s.d7.a s.d7.b ∗ p64 (spF + 0x1c0#64) s.d7.c) := by
  dsimp only [storesSimdBytes]
  rw [← join_8x40_ptsTo (spF + 0x88#64) rfl rfl rfl rfl rfl rfl rfl rfl,
      split_dir40_16_16_8 (spF + 0x88#64), split_dir40_32_8 ((spF + 0x88#64) + 40#64),
      split_dir40_16_16_8 ((spF + 0x88#64) + 80#64), split_dir40_16_16_8 ((spF + 0x88#64) + 120#64),
      split_dir40_32_8 ((spF + 0x88#64) + 160#64), split_dir40_16_16_8 ((spF + 0x88#64) + 200#64),
      split_dir40_32_8 ((spF + 0x88#64) + 240#64), split_dir40_32_8 ((spF + 0x88#64) + 280#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem storesSimdBytes_join_320 (spF : BitVec 64) (s : StoresSimd) :
    (p128x2 (spF + 0x320#64) s.d0.a s.d0.b ∗ p64 (spF + 0x340#64) s.d0.c ∗
      p128 (spF + 0x348#64) s.d1.a ∗ p128 (spF + 0x358#64) s.d1.b ∗ p64 (spF + 0x368#64) s.d1.c ∗
      p128x2 (spF + 0x370#64) s.d2.a s.d2.b ∗ p64 (spF + 0x390#64) s.d2.c ∗
      p128 (spF + 0x398#64) s.d3.a ∗ p128 (spF + 0x3a8#64) s.d3.b ∗ p64 (spF + 0x3b8#64) s.d3.c ∗
      p128x2 (spF + 0x3c0#64) s.d4.a s.d4.b ∗ p64 (spF + 0x3e0#64) s.d4.c ∗
      p128 (spF + 0x3e8#64) s.d5.a ∗ p128 (spF + 0x3f8#64) s.d5.b ∗ p64 (spF + 0x408#64) s.d5.c ∗
      p128 (spF + 0x410#64) s.d6.a ∗ p128 (spF + 0x420#64) s.d6.b ∗ p64 (spF + 0x430#64) s.d6.c ∗
      p128x2 (spF + 0x438#64) s.d7.a s.d7.b ∗ p64 (spF + 0x458#64) s.d7.c) =
    ptsTo (spF + 0x320#64) .full (storesSimdBytes s) := by
  dsimp only [storesSimdBytes]
  rw [← join_8x40_ptsTo (spF + 0x320#64) rfl rfl rfl rfl rfl rfl rfl rfl,
      split_dir40_32_8 (spF + 0x320#64), split_dir40_16_16_8 ((spF + 0x320#64) + 40#64),
      split_dir40_32_8 ((spF + 0x320#64) + 80#64), split_dir40_16_16_8 ((spF + 0x320#64) + 120#64),
      split_dir40_32_8 ((spF + 0x320#64) + 160#64), split_dir40_16_16_8 ((spF + 0x320#64) + 200#64),
      split_dir40_16_16_8 ((spF + 0x320#64) + 240#64), split_dir40_32_8 ((spF + 0x320#64) + 280#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem zip8_sep {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : SepProp} :
    ((a0 ∗ b0) ∗ (a1 ∗ b1) ∗ (a2 ∗ b2) ∗ (a3 ∗ b3) ∗ (a4 ∗ b4) ∗ (a5 ∗ b5) ∗ (a6 ∗ b6) ∗ (a7 ∗ b7)) =
      ((a0 ∗ a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7) ∗ (b0 ∗ b1 ∗ b2 ∗ b3 ∗ b4 ∗ b5 ∗ b6 ∗ b7)) := by
  have p2 : ∀ {x y z w : SepProp}, ((x ∗ y) ∗ (z ∗ w)) = ((x ∗ z) ∗ (y ∗ w)) := fun {x y z w} => by
    rw [sepConj_assoc, ← sepConj_assoc y z w, sepConj_comm y z, sepConj_assoc, ← sepConj_assoc]
  rw [p2 (x := a6) (y := b6) (z := a7) (w := b7), p2 (x := a5) (y := b5), p2 (x := a4) (y := b4),
      p2 (x := a3) (y := b3), p2 (x := a2) (y := b2), p2 (x := a1) (y := b1), p2 (x := a0) (y := b0)]

private theorem exI {α : Type} {L : SepProp} {P : α → SepProp} {x : α} (h : L ⊢ P x) :
    L ⊢ ∃ₛ y, P y := Entails.trans h (sepExists_intro P x)

theorem storesOwn_to_simdBytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (st : StoresState) :
    StoresOwn bug17Pl block ptr .full st ⊢
      ∃ₛ (cap0 : Nat) (buf0 : BitVec 64) (s : StoresSimd),
        ⌜cap0 < 2 ^ 63 ∧ s.d0.a = buf0 ++ BitVec.ofNat 64 cap0⌝ ∗
        ptsTo ptr .full (storesSimdBytes s) ∗ StoresRelocInv block st cap0 buf0 s := by
  unfold StoresOwn; apply pure_sepConj_elim_left; intro _
  refine Entails.trans (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (dirOwn_to_hdrBytes block _ _ _ _)))))))) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  iterate 16 (apply sepExists_elim; intro)
  rename_i c7' p7 c6' p6 c5' p5 c4' p4 c3' p3 c2' p2 c1' p1 cap0 buf0
  rw [zip8_sep]; refine Entails.trans (sepConj_elim_right _ _) ?_; rw [zip8_sep]
  have hc0_pure : DirHeapOwn block cap0 buf0 st.identityOwn ⊢
      ⌜cap0 < 2 ^ 63⌝ ∗ DirHeapOwn block cap0 buf0 st.identityOwn := by
    unfold DirHeapOwn; apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left hp.2.1 (pure_sepConj_intro_left hp Entails.rfl)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hc0_pure)) ?_
  rw [sepConj_assoc ⌜cap0 < 2 ^ 63⌝, sepConj_comm _ (⌜cap0 < 2 ^ 63⌝ ∗ _), sepConj_assoc]
  apply pure_sepConj_elim_left; intro hcap0; rw [sepConj_comm]
  simp only [dirHdrBytes_eq_simd]; rw [join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]
  apply exI (x := cap0); apply exI (x := buf0)
  refine exI (x :=
    ⟨⟨buf0 ++ BitVec.ofNat 64 cap0, (1#64 : BitVec 64) ++ BitVec.ofNat 64 st.identityOwn.length, 0#64⟩,
     ⟨p1 ++ BitVec.ofNat 64 c1', bug17Pl.atomAddr l51A.id ++ BitVec.ofNat 64 st.identityPeers.length, 10#64⟩,
     ⟨p2 ++ BitVec.ofNat 64 c2', bug17Pl.atomAddr l46A.id ++ BitVec.ofNat 64 st.signed.length, 15#64⟩,
     ⟨p3 ++ BitVec.ofNat 64 c3', bug17Pl.atomAddr l48A.id ++ BitVec.ofNat 64 st.kyberOneTime.length, 23#64⟩,
     ⟨p4 ++ BitVec.ofNat 64 c4', bug17Pl.atomAddr l49A.id ++ BitVec.ofNat 64 st.kyberLastResort.length, 26#64⟩,
     ⟨p5 ++ BitVec.ofNat 64 c5', bug17Pl.atomAddr l47A.id ++ BitVec.ofNat 64 st.oneTime.length, 17#64⟩,
     ⟨p6 ++ BitVec.ofNat 64 c6', bug17Pl.atomAddr cst8Atom.id ++ BitVec.ofNat 64 st.sessions.length, 8#64⟩,
     ⟨p7 ++ BitVec.ofNat 64 c7', bug17Pl.atomAddr l53A.id ++ BitVec.ofNat 64 st.pubDir.length, 6#64⟩⟩) ?_
  refine pure_sepConj_intro_left ⟨hcap0, rfl⟩ ?_; unfold storesSimdBytes StoresRelocInv
  refine sepConj_mono_right _ ?_
  apply exI (x := c1'); apply exI (x := c2'); apply exI (x := c3'); apply exI (x := c4')
  apply exI (x := c5'); apply exI (x := c6'); apply exI (x := c7')
  apply exI (x := p1); apply exI (x := p2); apply exI (x := p3); apply exI (x := p4)
  apply exI (x := p5); apply exI (x := p6); apply exI (x := p7)
  exact pure_sepConj_intro_left ⟨hcap0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl

theorem storesOwn_of_simdBytes (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} (hp320 : ptr.toNat + 320 ≤ 2 ^ 64) (st : StoresState)
    (cap0 : Nat) (buf0 : BitVec 64) (s : StoresSimd) :
    (ptsTo ptr .full (storesSimdBytes s) ∗ StoresRelocInv block st cap0 buf0 s) ⊢
      StoresOwn bug17Pl block ptr .full st := by
  unfold StoresRelocInv storesSimdBytes; simp only [AtomSep.sepExists_sepConj_right]
  iterate 14 (apply sepExists_elim; intro)
  rename_i c1' c2' c3' c4' c5' c6' c7' p1 p2 p3 p4 p5 p6 p7
  rw [sepConj_comm, sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨_, h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; simp only [← dirHdrBytes_eq_simd]
  rw [sepConj_comm, ← join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl, ← zip8_sep]
  unfold StoresOwn; refine pure_sepConj_intro_left hp320 ?_
  exact sepConj_mono (dirOwn_of_hdrBytes block (by omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega)) (dirOwn_of_hdrBytes block (by bv_omega))))))))

end BugInjection.Proofs.Computational.Bug17.MainSendKit
