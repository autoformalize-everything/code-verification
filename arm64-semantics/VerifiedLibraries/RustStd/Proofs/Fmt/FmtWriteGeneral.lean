/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite

import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWriteV4

/-!
# General Template Contracts for `core::fmt::write` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtWriteGeneral`)

Verifies `core::fmt::write` via ProofLib V4 (`FmtWriteV4.fmtWrite_lower_l2`) for arbitrary
null-terminated bytecode templates composed of short literals (`1..127` bytes), long literals
(`0..65535` bytes), default `{}` placeholders (`0xc0`), and static-option formatted placeholders
(static flags, width, precision, and optional explicit argument position, including zero-padded
integral specifiers).

Provides both the general piece-list contract (`fmt_write_pieces_atom_ok` / `fmt_write_pieces_sym_ok`)
and direct specializations for:
1. Single-argument static/zero-padded templates (`fmt_write_one_static_*`, `fmt_write_zero_pad_*`);
2. Single-argument `lit0 + {} + lit1` templates (`fmt_write_lit_arg_lit_*`);
3. Two-argument `lit0 + {} + lit1 + {} + lit2` templates (`fmt_write_two_arg_*`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4

public section

/-! ## 1. General Template Piece Model & Argument Table Representation -/

/-- A single bytecode piece in a null-terminated `core::fmt::Arguments` template stream. -/
inductive FmtPiece where
  /-- Short literal piece (`1 ≤ bs.length < 128`), encoded as `[bs.length] ++ bs`. -/
  | litShort (bs : List (BitVec 8))
  /-- Long literal piece (`bs.length < 65536`), encoded as `[0x80] ++ leBytes16 bs.length ++ bs`. -/
  | litLong (bs : List (BitVec 8))
  /-- Default unformatted placeholder `{}` (`0xc0`). -/
  | argDefault
  /-- Static-option formatted placeholder (`op &&& 0x80 ≠ 0`, `op ≠ 0x80`, `op ≠ 0xc0`,
      `op &&& 0x30 = 0`): bit 0 = 4B flags, bit 1 = 2B width, bit 2 = 2B prec, bit 3 = 2B pos. -/
  | argStatic (op : BitVec 8) (flags : BitVec 32) (width prec : BitVec 16) (pos : BitVec 16 := 0#16)

/-- Per-argument entry in a `core::fmt::Arguments` table. -/
structure FmtArgEntry (σ : Type) where
  valPtr : BitVec 64
  fmtFn  : BitVec 64
  res    : SepProp
  rel    : σ → σ → Bool → Prop

/-- Leading opcode byte of a `FmtPiece`. -/
@[expose] def FmtPiece.firstByte : FmtPiece → BitVec 8
  | .litShort bs => BitVec.ofNat 8 bs.length
  | .litLong _ => 0x80#8
  | .argDefault => 0xc0#8
  | .argStatic op _ _ _ _ => op

/-- Bytecode encoding of a single `FmtPiece`. -/
@[expose] def FmtPiece.bytes : FmtPiece → List (BitVec 8)
  | .litShort bs => BitVec.ofNat 8 bs.length :: bs
  | .litLong bs => 0x80#8 :: (leBytes16 (BitVec.ofNat 16 bs.length) ++ bs)
  | .argDefault => [0xc0#8]
  | .argStatic op flags width prec pos =>
      op ::
        ((if op.getLsbD 0 then leBytes32 flags else []) ++
         (if op.getLsbD 1 then leBytes16 width else []) ++
         (if op.getLsbD 2 then leBytes16 prec else []) ++
         (if op.getLsbD 3 then leBytes16 pos else []))

/-- Null-terminated template byte sequence for a list of pieces. -/
@[expose] def fmtTemplateBytes (pieces : List FmtPiece) : List (BitVec 8) :=
  pieces.flatMap FmtPiece.bytes ++ [0x00#8]

/-- Encode an optional literal byte list (`bs.length < 65536`) as zero or one `FmtPiece`. -/
@[expose] def fmtLitPieces (bs : List (BitVec 8)) : List FmtPiece :=
  if bs.isEmpty then []
  else if bs.length < 128 then [.litShort bs]
  else [.litLong bs]

/-- Encoded bytecode bytes for an optional literal (`bs.length < 65536`). -/
@[expose] def fmtLitBytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  (fmtLitPieces bs).flatMap FmtPiece.bytes

/-- Contiguous `16 * args.length`-byte argument table `[valPtr, fmtFn, ...]`. -/
@[expose] def fmtArgsTableBytes {σ : Type} (args : List (FmtArgEntry σ)) : List (BitVec 8) :=
  args.flatMap (fun a => leBytes64 a.valPtr ++ leBytes64 a.fmtFn)

/-- Separating conjunction of all argument resources in `args`. -/
@[expose] def fmtArgsRes {σ : Type} : List (FmtArgEntry σ) → SepProp
  | [] => emp
  | a :: rest => a.res ∗ fmtArgsRes rest

@[expose] def FmtPiece.effFlags : FmtPiece → BitVec 32
  | .argStatic op flags _ _ _ => if op.getLsbD 0 then flags else defaultFmtFlags
  | _ => defaultFmtFlags

@[expose] def FmtPiece.effWidth : FmtPiece → BitVec 16
  | .argStatic op _ width _ _ => if op.getLsbD 1 then width else 0#16
  | _ => 0#16

@[expose] def FmtPiece.effPrec : FmtPiece → BitVec 16
  | .argStatic op _ _ prec _ => if op.getLsbD 2 then prec else 0#16
  | _ => 0#16

@[expose] def FmtPiece.effArgIdx (curIdx : Nat) : FmtPiece → Nat
  | .argStatic op _ _ _ pos => if op.getLsbD 3 then pos.toNat else curIdx
  | _ => curIdx

@[expose] def FmtPiece.nextArgIdx (curIdx : Nat) : FmtPiece → Nat
  | .litShort _ => curIdx
  | .litLong _ => curIdx
  | .argDefault => curIdx + 1
  | .argStatic op _ _ _ pos => (if op.getLsbD 3 then pos.toNat else curIdx) + 1

@[expose] def fmtPiecesNextArgIdx : List FmtPiece → Nat → Nat
  | [], curIdx => curIdx
  | p :: rest, curIdx => fmtPiecesNextArgIdx rest (p.nextArgIdx curIdx)

@[expose] def fmtArgRelAt {σ : Type} : List (FmtArgEntry σ) → Nat → σ → σ → Bool → Prop
  | [], _ => fun _ _ _ => False
  | a :: _, 0 => a.rel
  | _ :: rest, idx + 1 => fmtArgRelAt rest idx

/-- State-transition relation for executing `pieces` sequentially from argument index `argIdx`. -/
@[expose] def FmtWriteStepRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (args : List (FmtArgEntry σ)) :
    List FmtPiece → Nat → σ → σ → Bool → Prop
  | [], _, s, s_out, failed => failed = false ∧ s_out = s
  | .litShort bs :: rest, argIdx, s, s_out, failed =>
      (failed = true ∧ onWrite s bs s_out true) ∨
      ∃ s_mid : σ, onWrite s bs s_mid false ∧ FmtWriteStepRel onWrite args rest argIdx s_mid s_out failed
  | .litLong bs :: rest, argIdx, s, s_out, failed =>
      (failed = true ∧ onWrite s bs s_out true) ∨
      ∃ s_mid : σ, onWrite s bs s_mid false ∧ FmtWriteStepRel onWrite args rest argIdx s_mid s_out failed
  | .argDefault :: rest, argIdx, s, s_out, failed =>
      (failed = true ∧ fmtArgRelAt args argIdx s s_out true) ∨
      ∃ s_mid : σ, fmtArgRelAt args argIdx s s_mid false ∧
        FmtWriteStepRel onWrite args rest (argIdx + 1) s_mid s_out failed
  | .argStatic op _ _ _ pos :: rest, argIdx, s, s_out, failed =>
      let idx := if op.getLsbD 3 then pos.toNat else argIdx
      (failed = true ∧ fmtArgRelAt args idx s s_out true) ∨
      ∃ s_mid : σ, fmtArgRelAt args idx s s_mid false ∧
        FmtWriteStepRel onWrite args rest (idx + 1) s_mid s_out failed

/-- Expected output bytes for an infallible byte-appending writer. -/
@[expose] def fmtPiecesExpectedBytes (argBytes : Nat → List (BitVec 8)) :
    List FmtPiece → Nat → List (BitVec 8)
  | [], _ => []
  | .litShort bs :: rest, argIdx => bs ++ fmtPiecesExpectedBytes argBytes rest argIdx
  | .litLong bs :: rest, argIdx => bs ++ fmtPiecesExpectedBytes argBytes rest argIdx
  | .argDefault :: rest, argIdx => argBytes argIdx ++ fmtPiecesExpectedBytes argBytes rest (argIdx + 1)
  | .argStatic op _ _ _ pos :: rest, argIdx =>
      let idx := if op.getLsbD 3 then pos.toNat else argIdx
      argBytes idx ++ fmtPiecesExpectedBytes argBytes rest (idx + 1)

theorem FmtWriteStepRel_append {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {args : List (FmtArgEntry σ)}
    (toBytes : σ → List (BitVec 8)) (argBytes : Nat → List (BitVec 8))
    (hWrite : ∀ s bs s' failed, onWrite s bs s' failed → failed = false ∧ toBytes s' = toBytes s ++ bs)
    (hArg : ∀ idx s s' failed, fmtArgRelAt args idx s s' failed → failed = false ∧ toBytes s' = toBytes s ++ argBytes idx) :
    ∀ (pieces : List FmtPiece) (argIdx : Nat) (s s_out : σ) (failed : Bool),
      FmtWriteStepRel onWrite args pieces argIdx s s_out failed →
      failed = false ∧ toBytes s_out = toBytes s ++ fmtPiecesExpectedBytes argBytes pieces argIdx
  | [], _, _, _, _, ⟨rfl, rfl⟩ => by simp [fmtPiecesExpectedBytes]
  | .litShort bs :: rest, argIdx, s, s_out, failed, h
  | .litLong bs :: rest, argIdx, s, s_out, failed, h => by
      rcases h with ⟨rfl, hw⟩ | ⟨sm, hw, hr⟩
      · cases (hWrite _ _ _ _ hw).1
      · have ⟨_, h1⟩ := hWrite _ _ _ _ hw
        have ⟨hf, h2⟩ := FmtWriteStepRel_append toBytes argBytes hWrite hArg rest argIdx sm s_out failed hr
        exact ⟨hf, by rw [h2, h1, List.append_assoc]; rfl⟩
  | .argDefault :: rest, argIdx, s, s_out, failed, h => by
      rcases h with ⟨rfl, ha⟩ | ⟨sm, ha, hr⟩
      · cases (hArg _ _ _ _ ha).1
      · have ⟨_, h1⟩ := hArg _ _ _ _ ha
        have ⟨hf, h2⟩ := FmtWriteStepRel_append toBytes argBytes hWrite hArg rest (argIdx + 1) sm s_out failed hr
        exact ⟨hf, by rw [h2, h1, List.append_assoc]; rfl⟩
  | .argStatic op _ _ _ pos :: rest, argIdx, s, s_out, failed, h => by
      rcases h with ⟨rfl, ha⟩ | ⟨sm, ha, hr⟩
      · cases (hArg _ _ _ _ ha).1
      · have ⟨_, h1⟩ := hArg _ _ _ _ ha
        have ⟨hf, h2⟩ := FmtWriteStepRel_append toBytes argBytes hWrite hArg rest
          ((if op.getLsbD 3 then pos.toNat else argIdx) + 1) sm s_out failed hr
        exact ⟨hf, by rw [h2, h1, List.append_assoc]; rfl⟩

/-- Generalized AAPCS64 callback contract for a `core::fmt::Arguments` formatter function
    `fmtFn(valPtr, fmtPtr)` with arbitrary `Formatter` fields `(flags, width, prec)` and
    relational writer transition `argRel`. -/
@[expose] def fmtArgRelSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argRel : σ → σ → Bool → Prop)
    (valPtr fmtPtr dataPtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    argRes ∗
    (∃ₛ fmtPost : List (BitVec 8), ⌜fmtPost.length = 24⌝ ∗ ptsTo fmtPtr .full fmtPost) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜argRel s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtArgRelSpec

/-- Lift a `FmtWrite.fmtArgSpec` callback contract into `fmtArgRelSpec`. -/
theorem fmtArgRelSpec_of_fmtArgSpec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (valPtr fmtPtr dataPtr : BitVec 64) (s : σ)
    (hok : AbiCallOk onExit entry ctx (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit entry ctx
      (fmtArgRelSpec vt argStackNeed argRes (fun a b f => vt.onWrite a argBytes b f)
        valPtr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 s) := by
  refine AbiCallOk.conseq (spec := fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)
    (Nat.le_refl _) (fun _ => by dsimp only [fmtArgSpec, fmtArgRelSpec]; exact Entails.refl _) (fun _ _ => ?_) hok
  dsimp only [fmtArgSpec, fmtArgRelSpec]
  refine sepConj_mono (Entails.refl _) (sepConj_mono ?_ (Entails.refl _))
  refine Entails.trans ?_
    (sepExists_intro (fun bs : List (BitVec 8) => ⌜bs.length = 24⌝ ∗ ptsTo fmtPtr .full bs)
      (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16))
  exact pure_sepConj_intro_left (formatterBytes_length dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) (Entails.refl _)

/-- Validity predicate for all pieces and argument references in `pieces`. -/
@[expose] def FmtPiecesArgsValid {σ : Type} (args : List (FmtArgEntry σ)) :
    List FmtPiece → Nat → Prop
  | [], _ => True
  | .litShort bs :: rest, argIdx => (1 ≤ bs.length ∧ bs.length < 128) ∧ FmtPiecesArgsValid args rest argIdx
  | .litLong bs :: rest, argIdx => bs.length < 65536 ∧ FmtPiecesArgsValid args rest argIdx
  | .argDefault :: rest, argIdx => argIdx < args.length ∧ FmtPiecesArgsValid args rest (argIdx + 1)
  | .argStatic op _ _ _ pos :: rest, argIdx =>
      let idx := if op.getLsbD 3 then pos.toNat else argIdx
      (op &&& 0x80#8 ≠ 0#8 ∧ op ≠ 0x80#8 ∧ op ≠ 0xc0#8 ∧ op &&& 0x30#8 = 0#8) ∧
      idx < args.length ∧ FmtPiecesArgsValid args rest (idx + 1)

/-- General AAPCS64 specification for `core::fmt::write(dataPtr, vt.vtablePtr, templatePtr, argsPtr)`
    on an arbitrary valid piece list `pieces` and argument table `args`. -/
@[expose] def fmtWritePiecesSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat)
    (pieces : List FmtPiece) (args : List (FmtArgEntry σ))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      argsPtr &&& 1#64 = 0#64 ∧ FmtPiecesArgsValid args pieces 0 ∧ args.length < 2 ^ 60⌝ ∗
    ptsTo templatePtr tdq (fmtTemplateBytes pieces) ∗
    ptsTo argsPtr adq (fmtArgsTableBytes args) ∗
    fmtArgsRes args ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq (fmtTemplateBytes pieces) ∗
    ptsTo argsPtr adq (fmtArgsTableBytes args) ∗
    fmtArgsRes args ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteStepRel vt.onWrite args pieces 0 s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtWritePiecesSpec

/-- Placeholder callback obligation for a piece list `pieces` starting from initial state `s0`. -/
@[expose] def FmtPiecesCallbacksOk {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat)
    (pieces : List FmtPiece) (args : List (FmtArgEntry σ))
    (dataPtr : BitVec 64) (s0 : σ) : Prop :=
  ∀ (pref suf : List FmtPiece) (p : FmtPiece),
    pieces = pref ++ p :: suf →
    (p = .argDefault ∨ ∃ op fl w pr pos, p = .argStatic op fl w pr pos) →
    ∀ (e : FmtArgEntry σ),
      args[p.effArgIdx (fmtPiecesNextArgIdx pref 0)]? = some e →
      ∀ (sCur : σ),
        FmtWriteStepRel vt.onWrite args pref 0 s0 sCur false →
        ∀ (fmtPtr : BitVec 64),
          fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
          AbiCallOk onExit e.fmtFn ctx
            (fmtArgRelSpec vt argStackNeed e.res e.rel e.valPtr fmtPtr dataPtr
              p.effFlags p.effWidth p.effPrec sCur)

end

/-! ## 2. Private V4, Bit-Vector, & Spatial Helpers -/

private theorem abiCallOk_inject_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec} (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx { spec with pre := fun rb => P ∗ spec.pre rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  refine Reaches.dupl_pers (Reaches.conseq ?_ (fun _ => Entails.refl _) (hok rb cap hsp hcap))
  dsimp only; refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hP)) ?_; sep_perm

private theorem wp_nil_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {env : List Val} {k : List Val → SepProp} {P : SepProp} (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit [] env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased envCtx { tlsBase := 0#64 } ab onExit env k P h

private theorem wp_load_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (Op.load w addrVar :: rest) env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_load_erased envCtx { tlsBase := 0#64 } ab onExit w addrVar rest env k
    P addr dq bs hAddr hLen hRest

private theorem wp_store_bupd_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {addr : BitVec 64} {val : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = val)
    (hBupd : P ⊢ |==> (ptsToUninit addr w.bytes ∗ F))
    (hRest : (F ∗ ptsTo addr .full (Val.encodeLE w val)) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (Op.store w addrVar valVar :: rest) env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_store_bupd_erased envCtx { tlsBase := 0#64 } ab onExit w addrVar valVar
    rest env k P F addr hAddr hBupd (by rwa [hVal])

private theorem wp_store_u_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {addr : BitVec 64} {val : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = val)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w val)) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (Op.store w addrVar valVar :: rest) env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_store_uninit_erased envCtx { tlsBase := 0#64 } ab onExit w addrVar valVar
    rest env k P addr hAddr (by rwa [hVal])

private theorem wp_callInd_e {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {tgt : BitVec 64} {spec : V4CallSpec SepProp} {P : SepProp}
    (hTgt : (envGet env tgtVar).as64 = tgt) (hCall : envCtx.callsInd tgt cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (Op.callInd tgtVar cc argVars :: rest) env k :=
  ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_callInd_erased envCtx { tlsBase := 0#64 } ab onExit tgtVar cc argVars
    rest env k tgt spec P hTgt hCall hRest

private theorem ptsTo_extract_va {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo addr dq bs :=
  assert_pure_left (AtomSep.ptsTo_va_bound hne)

private theorem fmtArgRelAt_of_getElem? {σ : Type} :
    ∀ (args : List (FmtArgEntry σ)) (idx : Nat) (e : FmtArgEntry σ),
      args[idx]? = some e → fmtArgRelAt args idx = e.rel
  | [], _, _, h => by simp at h
  | a :: _, 0, e, h => by simp at h; subst h; rfl
  | _ :: rest, idx + 1, e, h => fmtArgRelAt_of_getElem? rest idx e (by simpa using h)

private theorem fmtArgsTableBytes_length {σ : Type} :
    ∀ (args : List (FmtArgEntry σ)), (fmtArgsTableBytes args).length = 16 * args.length
  | [] => rfl
  | a :: rest => by
      have hrec := fmtArgsTableBytes_length rest
      unfold fmtArgsTableBytes at hrec ⊢
      simp only [List.flatMap_cons, List.length_append, AtomSep.length_leBytes64, List.length_cons]
      omega

private theorem fmtArgsRes_focus {σ : Type} :
    ∀ (args : List (FmtArgEntry σ)) (idx : Nat) (e : FmtArgEntry σ),
      args[idx]? = some e →
      ∃ F : SepProp, (fmtArgsRes args ⊢ e.res ∗ F) ∧ (e.res ∗ F ⊢ fmtArgsRes args)
  | [], _, _, h => by simp at h
  | a :: rest, 0, e, h => by simp at h; subst h; exact ⟨fmtArgsRes rest, Entails.refl _, Entails.refl _⟩
  | a :: rest, idx + 1, e, h => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨F, h1, h2⟩ := fmtArgsRes_focus rest idx e h
      exact ⟨a.res ∗ F,
        Entails.trans (sepConj_mono (Entails.refl _) h1) (by sep_perm),
        Entails.trans (by sep_perm : e.res ∗ a.res ∗ F ⊢ a.res ∗ e.res ∗ F) (sepConj_mono (Entails.refl _) h2)⟩

private theorem fmtArgsTable_focus {σ : Type} (argsPtr : BitVec 64) (adq : Dfrac)
    (args : List (FmtArgEntry σ)) (idx : Nat) (e : FmtArgEntry σ)
    (hLen : args.length < 2 ^ 60) (hAt : args[idx]? = some e) :
    ∃ F : SepProp,
      (ptsTo argsPtr adq (fmtArgsTableBytes args) ⊢
        ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 e.valPtr) ∗
        ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx) + 8#64) adq (leBytes64 e.fmtFn) ∗ F) ∧
      (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 e.valPtr) ∗
        ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx) + 8#64) adq (leBytes64 e.fmtFn) ∗ F ⊢
        ptsTo argsPtr adq (fmtArgsTableBytes args)) := by
  have hIdxLt : idx < args.length := by
    cases h : Nat.decLt idx args.length with
    | isTrue ht => exact ht
    | isFalse hf =>
      have : args[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hf)
      rw [this] at hAt; cases hAt
  have hSplit : args = args.take idx ++ [e] ++ args.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx args).symm
    have heq : args[idx] = e := by rw [List.getElem?_eq_getElem hIdxLt] at hAt; exact Option.some.inj hAt
    have h2 : args.drop idx = e :: args.drop (idx + 1) := by rw [List.drop_eq_getElem_cons hIdxLt, heq]
    rw [h2] at h1; simpa [List.append_assoc] using h1
  let preBs := fmtArgsTableBytes (args.take idx)
  let sufBs := fmtArgsTableBytes (args.drop (idx + 1))
  have hBytesEq : fmtArgsTableBytes args = preBs ++ (leBytes64 e.valPtr ++ leBytes64 e.fmtFn) ++ sufBs :=
    (congrArg fmtArgsTableBytes hSplit).trans (by simp [fmtArgsTableBytes, preBs, sufBs, List.flatMap_append, List.append_assoc])
  have hPreLen : preBs.length = 16 * idx := by
    simp [preBs, fmtArgsTableBytes_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hIdxLt)]
  have hSufLen : sufBs.length = 16 * (args.length - (idx + 1)) := by
    simp [sufBs, fmtArgsTableBytes_length, List.length_drop]
  have hTotal : (fmtArgsTableBytes args).length ≤ 2 ^ 64 := by rw [fmtArgsTableBytes_length]; omega
  have h1 : ptsTo argsPtr adq (preBs ++ ((leBytes64 e.valPtr ++ leBytes64 e.fmtFn) ++ sufBs)) =
      (ptsTo argsPtr adq preBs ∗
        ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq ((leBytes64 e.valPtr ++ leBytes64 e.fmtFn) ++ sufBs)) := by
    have hle : preBs.length + ((leBytes64 e.valPtr ++ leBytes64 e.fmtFn) ++ sufBs).length ≤ 2 ^ 64 := by
      have : (fmtArgsTableBytes args).length = preBs.length + ((leBytes64 e.valPtr ++ leBytes64 e.fmtFn) ++ sufBs).length := by
        rw [hBytesEq]; simp [List.length_append]
      omega
    rw [ptsTo_append hle, hPreLen]
  have h2 : ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq ((leBytes64 e.valPtr ++ leBytes64 e.fmtFn) ++ sufBs) =
      (ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx)) adq (leBytes64 e.valPtr) ∗
        ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx) + 8#64) adq (leBytes64 e.fmtFn) ∗
        ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx) + 16#64) adq sufBs) := by
    rw [ptsTo_append (by simp [hSufLen]; omega),
        ptsTo_append (by simp), AtomSep.length_leBytes64,
        show (leBytes64 e.valPtr ++ leBytes64 e.fmtFn).length = 16 by simp]
    sep_perm
  refine ⟨ptsTo argsPtr adq preBs ∗ ptsTo (argsPtr + BitVec.ofNat 64 (16 * idx) + 16#64) adq sufBs, ?_, ?_⟩
  · rw [hBytesEq, List.append_assoc, h1, h2]; sep_perm
  · rw [hBytesEq, List.append_assoc, h1, h2]; sep_perm

private theorem decodeLE_w8_eq (b : BitVec 8) : Val.decodeLE .w8 [b] = .int .w8 b := rfl
private theorem decodeLE_w16_eq (v : BitVec 16) : Val.decodeLE .w16 (leBytes16 v) = .int .w16 v := by
  rw [← val_encodeLE_w16]; exact Val.decodeLE_encodeLE .w16 rfl
private theorem decodeLE_w32_eq (v : BitVec 32) : Val.decodeLE .w32 (leBytes32 v) = .int .w32 v := by
  rw [← val_encodeLE_w32]; exact Val.decodeLE_encodeLE .w32 rfl
private theorem decodeLE_w64_eq (v : BitVec 64) : Val.decodeLE .w64 (leBytes64 v) = .int .w64 v := by
  rw [← val_encodeLE_w64]; exact Val.decodeLE_encodeLE .w64 rfl

private theorem bv8_lt128_high (n : Nat) (h : n < 128) :
    (((BitVec.ofNat 8 n).zeroExtend 64 &&& 0x80#64) != 0#64) = false := by
  have hlt : BitVec.ofNat 8 n < 0x80#8 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h
  have aux : ∀ x : BitVec 8, x < 0x80#8 → ((x.zeroExtend 64 &&& 0x80#64) != 0#64) = false := fun x hx => by bv_solve
  exact aux _ hlt

private theorem defaultFlags64_eq :
    (bvInsertBits 16 16 (0x20#32 : BitVec 32) (0x6000#32 : BitVec 32)).zeroExtend 64 = 0x60000020#64 := by decide
private theorem leBytes64_defaultFlags :
    leBytes64 (0x60000020#64 : BitVec 64) = leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16) := by decide

private theorem bv8_bit0_ne (op : BitVec 8) : ((op.zeroExtend 64 &&& 1#64) != 0#64) = op.getLsbD 0 := by bv_solve
private theorem bv8_bit1_ne (op : BitVec 8) : ((op.zeroExtend 64 &&& 2#64) != 0#64) = op.getLsbD 1 := by bv_solve
private theorem bv8_bit1_eq (op : BitVec 8) : ((op.zeroExtend 64 &&& 2#64) == 0#64) = !op.getLsbD 1 := by bv_solve
private theorem bv8_bit2_ne (op : BitVec 8) : ((op.zeroExtend 64 &&& 4#64) != 0#64) = op.getLsbD 2 := by bv_solve
private theorem bv8_bit2_eq (op : BitVec 8) : ((op.zeroExtend 64 &&& 4#64) == 0#64) = !op.getLsbD 2 := by bv_solve
private theorem bv8_bit3_ne (op : BitVec 8) : ((op.zeroExtend 64 &&& 8#64) != 0#64) = op.getLsbD 3 := by bv_solve
private theorem bv8_bit3_eq (op : BitVec 8) : ((op.zeroExtend 64 &&& 8#64) == 0#64) = !op.getLsbD 3 := by bv_solve
private theorem bv8_static_10 (op : BitVec 8) (h : op &&& 0x30#8 = 0#8) :
    ((op.zeroExtend 64 &&& 0x10#64) != 0#64) = false := by bv_solve
private theorem bv8_static_20 (op : BitVec 8) (h : op &&& 0x30#8 = 0#8) :
    ((op.zeroExtend 64 &&& 0x20#64) == 0#64) = true := by bv_solve
private theorem bv8_high_ne (op : BitVec 8) (h : op &&& 0x80#8 ≠ 0#8) :
    ((op.zeroExtend 64 &&& 0x80#64) != 0#64) = true := by bv_solve
private theorem bv8_nz_32 (op : BitVec 8) (h : op &&& 0x80#8 ≠ 0#8) :
    (op.zeroExtend 32 == 0#32) = false := by bv_solve
private theorem bv8_ne_80_32 (op : BitVec 8) (h : op ≠ 0x80#8) :
    ((op.zeroExtend 64).truncate 32 == 0x80#32) = false := by bv_solve
private theorem bv8_ne_c0_32 (op : BitVec 8) (h : op ≠ 0xc0#8) :
    ((op.zeroExtend 64).truncate 32 == 0xc0#32) = false := by bv_solve

private theorem bv_res_flag_ne (failed : Bool) (x : BitVec 64)
    (htr : x.truncate 32 = if failed then 1#32 else 0#32) :
    ((x &&& 1#64) != 0#64) = failed := by cases failed <;> bv_solve

private theorem bv_res_flag_eq (failed : Bool) (x : BitVec 64)
    (htr : x.truncate 32 = if failed then 1#32 else 0#32) :
    ((x &&& 1#64) == 0#64) = !failed := by cases failed <;> bv_solve

private theorem bv64_shl4_ofNat {k : Nat} : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

private theorem bv64_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem fmtWriteStepRel_trans {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop} {args : List (FmtArgEntry σ)} :
    ∀ (p1 p2 : List FmtPiece) (argIdx : Nat) (s0 s1 s2 : σ) (failed : Bool),
      FmtWriteStepRel onWrite args p1 argIdx s0 s1 false →
      FmtWriteStepRel onWrite args p2 (fmtPiecesNextArgIdx p1 argIdx) s1 s2 failed →
      FmtWriteStepRel onWrite args (p1 ++ p2) argIdx s0 s2 failed
  | [], _, _, _, _, _, _, ⟨_, rfl⟩, h2 => h2
  | .litShort _ :: rest, p2, argIdx, _, s1, s2, failed, h1, h2 => by
      rcases h1 with ⟨hc, _⟩ | ⟨sm, hw, hr⟩
      · cases hc
      · exact Or.inr ⟨sm, hw, fmtWriteStepRel_trans rest p2 argIdx sm s1 s2 failed hr h2⟩
  | .litLong _ :: rest, p2, argIdx, _, s1, s2, failed, h1, h2 => by
      rcases h1 with ⟨hc, _⟩ | ⟨sm, hw, hr⟩
      · cases hc
      · exact Or.inr ⟨sm, hw, fmtWriteStepRel_trans rest p2 argIdx sm s1 s2 failed hr h2⟩
  | .argDefault :: rest, p2, argIdx, _, s1, s2, failed, h1, h2 => by
      rcases h1 with ⟨hc, _⟩ | ⟨sm, ha, hr⟩
      · cases hc
      · exact Or.inr ⟨sm, ha, fmtWriteStepRel_trans rest p2 (argIdx + 1) sm s1 s2 failed hr h2⟩
  | .argStatic op _ _ _ pos :: rest, p2, argIdx, _, s1, s2, failed, h1, h2 => by
      rcases h1 with ⟨hc, _⟩ | ⟨sm, ha, hr⟩
      · cases hc
      · exact Or.inr ⟨sm, ha, fmtWriteStepRel_trans rest p2
          ((if op.getLsbD 3 then pos.toNat else argIdx) + 1) sm s1 s2 failed hr h2⟩

private theorem fmtPiecesNextArgIdx_append :
    ∀ (p1 p2 : List FmtPiece) (idx : Nat),
      fmtPiecesNextArgIdx (p1 ++ p2) idx = fmtPiecesNextArgIdx p2 (fmtPiecesNextArgIdx p1 idx)
  | [], _, _ => rfl
  | p :: rest, p2, idx => fmtPiecesNextArgIdx_append rest p2 (p.nextArgIdx idx)

private theorem formatterBytes_of_three_u64 (ab0 dataPtr vtablePtr : BitVec 64) :
    (ptsTo ab0 .full (leBytes64 dataPtr) ∗
      ptsTo (ab0 + 8#64) .full (leBytes64 vtablePtr) ∗
      ptsTo (ab0 + 16#64) .full (leBytes64 0x60000020#64)) =
    ptsTo ab0 .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) := by
  dsimp only [formatterBytes]; rw [← leBytes64_defaultFlags]
  have h16 : ab0 + 8#64 + 8#64 = ab0 + 16#64 := by bv_omega
  rw [ptsTo_append (by simp), AtomSep.length_leBytes64, ptsTo_append (by simp), AtomSep.length_leBytes64, h16]

private theorem formatterBytes_of_five_fields (ab0 dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    (ptsTo ab0 .full (leBytes64 dataPtr) ∗
      ptsTo (ab0 + 8#64) .full (leBytes64 vtablePtr) ∗
      ptsTo (ab0 + 16#64) .full (leBytes32 flags) ∗
      ptsTo (ab0 + 20#64) .full (leBytes16 width) ∗
      ptsTo (ab0 + 22#64) .full (leBytes16 prec)) =
    ptsTo ab0 .full (formatterBytes dataPtr vtablePtr flags width prec) := by
  dsimp only [formatterBytes]
  rw [ptsTo_append (by simp), AtomSep.length_leBytes64,
      ptsTo_append (by simp), AtomSep.length_leBytes64, show ab0 + 8#64 + 8#64 = ab0 + 16#64 by bv_omega,
      ptsTo_append (by simp), AtomSep.length_leBytes32, show ab0 + 16#64 + 4#64 = ab0 + 20#64 by bv_omega,
      ptsTo_append (by simp), AtomSep.length_leBytes16, show ab0 + 20#64 + 2#64 = ab0 + 22#64 by bv_omega]

private theorem uninit24_split_three (ab0 : BitVec 64) :
    ptsToUninit ab0 24 =
      (ptsToUninit (ab0 + 8#64) 8 ∗ ptsToUninit (ab0 + 16#64) 8 ∗ ptsToUninit ab0 8) := by
  rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_split ab0 8 16 (by decide),
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_split (ab0 + 8#64) 8 8 (by decide),
      show ab0 + 8#64 + 8#64 = ab0 + 16#64 by bv_omega]
  sep_perm

private theorem uninit24_split_five (ab0 : BitVec 64) :
    ptsToUninit ab0 24 =
      (ptsToUninit (ab0 + 16#64) 4 ∗ ptsToUninit (ab0 + 20#64) 2 ∗ ptsToUninit (ab0 + 22#64) 2 ∗
        ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 8#64) 8) := by
  rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_split ab0 8 16 (by decide),
      show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_split (ab0 + 8#64) 8 8 (by decide),
      show ab0 + 8#64 + 8#64 = ab0 + 16#64 by bv_omega,
      show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_split (ab0 + 16#64) 4 4 (by decide),
      show ab0 + 16#64 + 4#64 = ab0 + 20#64 by bv_omega,
      show (4 : Nat) = 2 + 2 from rfl, ptsToUninit_split (ab0 + 20#64) 2 2 (by decide),
      show ab0 + 20#64 + 2#64 = ab0 + 22#64 by bv_omega]
  sep_perm

private def writeStrV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr strPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (s : σ) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    ⌜args = [.int .w64 dataPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr dq bs ∗ vt.recv dataPtr s false
  post := fun _ rs =>
    ptsTo strPtr dq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
      ⌜rs = [.int .w64 r0] ∧ vt.onWrite s bs s' failed ∧
        r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

private def fmtArgV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argRes : SepProp) (argRel : σ → σ → Bool → Prop)
    (valPtr fmtPtr dataPtr : BitVec 64) (flags : BitVec 32) (width prec : BitVec 16) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre := fun args =>
    ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr]⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ rs =>
    argRes ∗
    (∃ₛ fmtPost : List (BitVec 8), ⌜fmtPost.length = 24⌝ ∗ ptsTo fmtPtr .full fmtPost) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
      ⌜rs = [.int .w64 r0] ∧ argRel s s' failed ∧
        r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

/-- Bundled invariant context for the `fmtWrite_l2` loop proof. -/
private structure FmtLoopCtx (onExit : ProcessOutcome → Prop) (ctx : SepProp) (σ : Type) where
  vt          : FmtWriteVtable onExit ctx σ
  envCtx      : Arm64EnvCtx
  ab          : AllocaId → BitVec 64
  hAbUb       : (ab 0).toNat + 24 ≤ 2 ^ 64
  pieces      : List FmtPiece
  args        : List (FmtArgEntry σ)
  dataPtr     : BitVec 64
  templatePtr : BitVec 64
  tdq         : Dfrac
  argsPtr     : BitVec 64
  adq         : Dfrac
  s0          : σ
  hArgsLen    : args.length < 2 ^ 60
  hWriteCall  : ∀ (strPtr : BitVec 64) (bs : List (BitVec 8)) (s : σ),
    envCtx.callsInd vt.writeStrFn (ccId_gpr 3 1) (writeStrV4Spec vt dataPtr strPtr tdq bs s)
  hArgCall    : ∀ (pref suf : List FmtPiece) (p : FmtPiece),
    pieces = pref ++ p :: suf →
    (p = .argDefault ∨ ∃ op fl w pr pos, p = .argStatic op fl w pr pos) →
    ∀ (e : FmtArgEntry σ),
      args[p.effArgIdx (fmtPiecesNextArgIdx pref 0)]? = some e →
      ∀ (sCur : σ), FmtWriteStepRel vt.onWrite args pref 0 s0 sCur false →
        envCtx.callsInd e.fmtFn (ccId_gpr 2 1)
          (fmtArgV4Spec vt e.res e.rel e.valPtr (ab 0) dataPtr p.effFlags p.effWidth p.effPrec sCur)

private def FmtLoopCtx.post {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (c : FmtLoopCtx onExit ctx σ) (rs : List Val) : SepProp :=
  |==> (allocaRes fmtWrite_l2.allocas c.ab ∗
    (ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces) ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
        ⌜rs = [.int .w64 r0] ∧ FmtWriteStepRel c.vt.onWrite c.args c.pieces 0 c.s0 s' failed ∧
          r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        c.vt.recv c.dataPtr s' failed))

private abbrev FmtLoopCtx.wp {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (c : FmtLoopCtx onExit ctx σ) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased c.envCtx { tlsBase := 0#64 } fmtWrite_l2 c.ab c.post c.post
    (fun out _ => onExit out) bid args

private theorem exit_block_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (c : FmtLoopCtx onExit ctx σ) (sOut : σ) (failed : Bool) (allocaOwn : SepProp)
    (hRec : allocaOwn ⊢ |==> ptsToUninit (c.ab 0) 24)
    (hRel : FmtWriteStepRel c.vt.onWrite c.args c.pieces 0 c.s0 sOut failed) :
    (allocaOwn ∗ ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces) ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗
      c.vt.recv c.dataPtr sOut failed) ⊢ c.wp (if failed then 31 else 30) [] := by
  have hBody : ∀ (r0 : BitVec 64), r0.truncate 32 = (if failed then 1#32 else 0#32) →
      (allocaOwn ∗ ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗
        c.vt.recv c.dataPtr sOut failed) ⊢ c.post [.int .w64 r0] := by
    intro r0 hr0
    dsimp only [FmtLoopCtx.post, fmtWrite_l2]; rw [allocaRes_singleton]
    refine Entails.trans (sepConj_mono hRec (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    have hEx : c.vt.recv c.dataPtr sOut failed ⊢
        ∃ₛ f : Bool, ∃ₛ s' : σ, ∃ₛ rv : BitVec 64,
          ⌜[Val.int .w64 r0] = [.int .w64 rv] ∧ FmtWriteStepRel c.vt.onWrite c.args c.pieces 0 c.s0 s' f ∧
            rv.truncate 32 = (if f then 1#32 else 0#32)⌝ ∗ c.vt.recv c.dataPtr s' f := by
      refine Entails.trans ?_ (sepExists_intro _ failed)
      refine Entails.trans ?_ (sepExists_intro _ sOut)
      refine Entails.trans ?_ (sepExists_intro _ r0)
      exact pure_sepConj_intro_left ⟨rfl, hRel, hr0⟩ (Entails.refl _)
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hEx)))) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact Entails.trans (pure_sepConj_intro_left c.hAbUb (Entails.refl _)) (by sep_perm)
  cases failed
  · wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    wp_erased_enter; refine wp_nil_e ?_; wp_erased_term; exact hBody 0#64 (by decide)
  · wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    wp_erased_enter; refine wp_nil_e ?_; wp_erased_term; exact hBody 1#64 (by decide)

/-- Unpack existential postcondition of `writeStrV4Spec`. -/
private theorem writeStr_post_elim {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    {vt : FmtWriteVtable onExit ctx σ} {dataPtr strPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {sCur : σ} {argVals retVals : List Val} {R Q : SepProp}
    (h : ∀ (failed : Bool) (s' : σ) (r0 : BitVec 64),
      retVals = [.int .w64 r0] → vt.onWrite sCur bs s' failed →
      r0.truncate 32 = (if failed then 1#32 else 0#32) →
      (R ∗ ptsTo strPtr dq bs ∗ vt.recv dataPtr s' failed) ⊢ Q) :
    (R ∗ (writeStrV4Spec vt dataPtr strPtr dq bs sCur).post argVals retVals) ⊢ Q := by
  dsimp only [writeStrV4Spec]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
      ⌜retVals = [.int .w64 r0] ∧ vt.onWrite sCur bs s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed) ∗ (R ∗ ptsTo strPtr dq bs)) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun failed => ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun s' => ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun r0 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜retVals = [.int .w64 r0] ∧ vt.onWrite sCur bs s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
    (R ∗ ptsTo strPtr dq bs ∗ vt.recv dataPtr s' failed))
    (pure_sepConj_elim_left fun ⟨hRet, hW, hTr⟩ => h failed s' r0 hRet hW hTr)

/-- Unpack existential postcondition of `fmtArgV4Spec`. -/
private theorem fmtArg_post_elim {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    {vt : FmtWriteVtable onExit ctx σ} {argRes : SepProp} {argRel : σ → σ → Bool → Prop}
    {valPtr fmtPtr dataPtr : BitVec 64} {fl : BitVec 32} {w pr : BitVec 16} {sCur : σ}
    {argVals retVals : List Val} {R Q : SepProp}
    (h : ∀ (fmtPost : List (BitVec 8)) (failed : Bool) (s' : σ) (r0 : BitVec 64),
      (ptsTo fmtPtr .full fmtPost ⊢ |==> ptsToUninit fmtPtr 24) →
      retVals = [.int .w64 r0] → argRel sCur s' failed →
      r0.truncate 32 = (if failed then 1#32 else 0#32) →
      (ptsTo fmtPtr .full fmtPost ∗ R ∗ argRes ∗ vt.recv dataPtr s' failed) ⊢ Q) :
    (R ∗ (fmtArgV4Spec vt argRes argRel valPtr fmtPtr dataPtr fl w pr sCur).post argVals retVals) ⊢ Q := by
  dsimp only [fmtArgV4Spec]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ fmtPost : List (BitVec 8), ⌜fmtPost.length = 24⌝ ∗ ptsTo fmtPtr .full fmtPost) ∗
    (R ∗ argRes ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
      ⌜retVals = [.int .w64 r0] ∧ argRel sCur s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed)) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun fmtPost => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜fmtPost.length = 24⌝ ∗ (ptsTo fmtPtr .full fmtPost ∗
    R ∗ argRes ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
      ⌜retVals = [.int .w64 r0] ∧ argRel sCur s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed)) (pure_sepConj_elim_left fun hLen => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
      ⌜retVals = [.int .w64 r0] ∧ argRel sCur s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed) ∗ (ptsTo fmtPtr .full fmtPost ∗ R ∗ argRes)) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun failed => ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun s' => ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun r0 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜retVals = [.int .w64 r0] ∧ argRel sCur s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
    (ptsTo fmtPtr .full fmtPost ∗ R ∗ argRes ∗ vt.recv dataPtr s' failed))
    (pure_sepConj_elim_left fun ⟨hRet, hRel, hTr⟩ =>
      h fmtPost failed s' r0 (by have hu := ptsTo_uninit_of_full fmtPtr fmtPost; rwa [hLen] at hu) hRet hRel hTr)

/-- Leading-byte split and suffix invariants shared by Block 1 (entry) and Block 5 (loop header). -/
private theorem firstByte_split {σ : Type} {args : List (FmtArgEntry σ)}
    {p : FmtPiece} {pref suf : List FmtPiece} {curTplPtr : BitVec 64} {tdq : Dfrac}
    (hValid : FmtPiecesArgsValid args (p :: suf) (fmtPiecesNextArgIdx pref 0))
    (hTplUb : curTplPtr.toNat + ((p :: suf).flatMap FmtPiece.bytes ++ [0x00#8]).length ≤ 2 ^ 64) :
    (∃ tailBs,
      ptsTo curTplPtr tdq ((p :: suf).flatMap FmtPiece.bytes ++ [0x00#8]) =
        (ptsTo curTplPtr tdq [p.firstByte] ∗ ptsTo (curTplPtr + 1#64) tdq tailBs) ∧
      (p.firstByte.zeroExtend 32 == 0#32) = false) ∧
    (curTplPtr + BitVec.ofNat 64 p.bytes.length).toNat + (suf.flatMap FmtPiece.bytes ++ [0x00#8]).length ≤ 2 ^ 64 ∧
    FmtPiecesArgsValid args suf (fmtPiecesNextArgIdx (pref ++ [p]) 0) := by
  have hFb : ∃ tailBs, (p :: suf).flatMap FmtPiece.bytes ++ [0x00#8] = [p.firstByte] ++ tailBs ∧
      (p.firstByte.zeroExtend 32 == 0#32) = false := by
    cases p with
    | litShort bs =>
      rcases hValid with ⟨⟨hLo, hHi⟩, _⟩
      refine ⟨bs ++ (suf.flatMap FmtPiece.bytes ++ [0x00#8]),
        by simp [FmtPiece.firstByte, FmtPiece.bytes, List.append_assoc], ?_⟩
      apply beq_false_of_ne; intro h0; have := congrArg BitVec.toNat h0
      simp [FmtPiece.firstByte, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bs.length < 256)] at this; omega
    | litLong bs =>
      exact ⟨leBytes16 (BitVec.ofNat 16 bs.length) ++ bs ++ (suf.flatMap FmtPiece.bytes ++ [0x00#8]),
        by simp [FmtPiece.firstByte, FmtPiece.bytes, List.append_assoc], by simp [FmtPiece.firstByte]⟩
    | argDefault =>
      exact ⟨suf.flatMap FmtPiece.bytes ++ [0x00#8], by simp [FmtPiece.firstByte, FmtPiece.bytes], by simp [FmtPiece.firstByte]⟩
    | argStatic op _ _ _ _ =>
      simp only [FmtPiece.firstByte, FmtPiece.bytes, List.flatMap_cons, List.cons_append]
      exact ⟨_, rfl, bv8_nz_32 op hValid.1.1⟩
  obtain ⟨tailBs, hEq, hNz⟩ := hFb
  refine ⟨⟨tailBs, ?_, hNz⟩, ?_, ?_⟩
  · have hl : 1 + tailBs.length ≤ 2 ^ 64 := by
      have : ((p :: suf).flatMap FmtPiece.bytes ++ [0x00#8]).length = 1 + tailBs.length := by rw [hEq]; simp; omega
      omega
    rw [hEq]; exact ptsTo_append hl
  · have hlen : ((p :: suf).flatMap FmtPiece.bytes ++ [0x00#8]).length =
        p.bytes.length + (suf.flatMap FmtPiece.bytes ++ [0x00#8]).length := by simp [List.append_assoc]
    have hsufPos : 1 ≤ (suf.flatMap FmtPiece.bytes ++ [0x00#8]).length := by simp
    rw [hlen] at hTplUb; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [fmtPiecesNextArgIdx_append]
    cases p <;> simp only [FmtPiecesArgsValid, fmtPiecesNextArgIdx, FmtPiece.nextArgIdx] at hValid ⊢
    · exact hValid.2
    · exact hValid.2
    · exact hValid.2
    · exact hValid.2.2

private theorem block25_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (c : FmtLoopCtx onExit ctx σ) (pref suf : List FmtPiece) (p : FmtPiece)
    (nextTplPtr : BitVec 64) (sCur : σ) (e : FmtArgEntry σ)
    (flags : BitVec 32) (width prec : BitVec 16) (effIdx : Nat) (allocaOwn F_tpl : SepProp)
    (hRec : allocaOwn ⊢ |==> ptsToUninit (c.ab 0) 24) (hAt : c.args[effIdx]? = some e)
    (hStepFail : ∀ sOut, e.rel sCur sOut true → FmtWriteStepRel c.vt.onWrite c.args c.pieces 0 c.s0 sOut true)
    (hStepOk : ∀ sMid, e.rel sCur sMid false → FmtWriteStepRel c.vt.onWrite c.args (pref ++ [p]) 0 c.s0 sMid false)
    (hCall : c.envCtx.callsInd e.fmtFn (ccId_gpr 2 1)
      (fmtArgV4Spec c.vt e.res e.rel e.valPtr (c.ab 0) c.dataPtr flags width prec sCur))
    (hMergeTpl : (F_tpl ∗ ptsTo nextTplPtr c.tdq (suf.flatMap FmtPiece.bytes ++ [0x00#8])) ⊢
      ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces))
    (hCont : ∀ (sMid : σ) (allocaOwn' : SepProp),
      (allocaOwn' ⊢ |==> ptsToUninit (c.ab 0) 24) →
      FmtWriteStepRel c.vt.onWrite c.args (pref ++ [p]) 0 c.s0 sMid false →
      (allocaOwn' ∗ F_tpl ∗ ptsTo nextTplPtr c.tdq (suf.flatMap FmtPiece.bytes ++ [0x00#8]) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sMid false) ⊢
        c.wp 5 [.int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 nextTplPtr,
          .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 (effIdx + 1)), .int .w64 0x60000020#64]) :
    (allocaOwn ∗ F_tpl ∗ ptsTo nextTplPtr c.tdq (suf.flatMap FmtPiece.bytes ++ [0x00#8]) ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false) ⊢
      c.wp 25 [.int .w64 (flags.zeroExtend 64), .int .w64 (width.zeroExtend 64), .int .w64 (prec.zeroExtend 64),
        .int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 nextTplPtr,
        .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 effIdx), .int .w64 0x60000020#64] := by
  obtain ⟨F_args, hArgsSplit, hArgsJoin⟩ := fmtArgsTable_focus c.argsPtr c.adq c.args effIdx e c.hArgsLen hAt
  obtain ⟨F_res, hResSplit, hResJoin⟩ := fmtArgsRes_focus c.args effIdx e hAt
  let T_suf := ptsTo nextTplPtr c.tdq (suf.flatMap FmtPiece.bytes ++ [0x00#8])
  let A0 := ptsTo (c.argsPtr + BitVec.ofNat 64 (16 * effIdx)) c.adq (leBytes64 e.valPtr)
  let A1 := ptsTo (c.argsPtr + BitVec.ofNat 64 (16 * effIdx) + 8#64) c.adq (leBytes64 e.fmtFn)
  let R_call := F_tpl ∗ T_suf ∗ A0 ∗ A1 ∗ F_args ∗ F_res
  let R_inv := R_call ∗ e.res ∗ c.vt.recv c.dataPtr sCur false
  have hPreSplit : (allocaOwn ∗ F_tpl ∗ T_suf ∗ ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗
      fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false) ⊢ (allocaOwn ∗ R_inv) := by
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono hArgsSplit (sepConj_mono hResSplit (Entails.refl _)))))) ?_
    dsimp only [R_inv, R_call]; sep_perm
  refine Entails.trans hPreSplit ?_
  wp_erased_enter; wp_erased_pure
  let U0 := ptsToUninit (c.ab 0) 8; let U8 := ptsToUninit (c.ab 0 + 8#64) 8
  let U20 := ptsToUninit (c.ab 0 + 20#64) 2; let U22 := ptsToUninit (c.ab 0 + 22#64) 2
  let S16 := ptsTo (c.ab 0 + 16#64) .full (leBytes32 flags)
  let S20 := ptsTo (c.ab 0 + 20#64) .full (leBytes16 width)
  let S22 := ptsTo (c.ab 0 + 22#64) .full (leBytes16 prec)
  let S0 := ptsTo (c.ab 0) .full (leBytes64 c.dataPtr)
  let S8 := ptsTo (c.ab 0 + 8#64) .full (leBytes64 c.vt.vtablePtr)
  have hBupd : (allocaOwn ∗ R_inv) ⊢ |==> (ptsToUninit (c.ab 0 + 16#64) 4 ∗ (U20 ∗ U22 ∗ U0 ∗ U8 ∗ R_inv)) := by
    refine Entails.trans (sepConj_mono hRec (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [uninit24_split_five]; sep_perm
  have hFl32 : (flags.zeroExtend 64).truncate 32 = flags := by bv_solve
  have hW16 : (width.zeroExtend 64).truncate 16 = width := by bv_solve
  have hP16 : (prec.zeroExtend 64).truncate 16 = prec := by bv_solve
  refine wp_store_bupd_e (addr := c.ab 0 + 16#64) (val := .int .w32 flags) rfl (congrArg (Val.int .w32) hFl32) hBupd ?_
  rw [val_encodeLE_w32]; wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ U20 ∗ (U22 ∗ U0 ∗ U8 ∗ S16 ∗ R_inv)) ?_
  dsimp only [U20]
  refine wp_store_u_e (w := .w16) (addr := c.ab 0 + 20#64) (val := .int .w16 width) rfl (congrArg (Val.int .w16) hW16) ?_
  rw [val_encodeLE_w16]
  let R_l := F_tpl ∗ T_suf ∗ F_args ∗ F_res ∗ e.res ∗ c.vt.recv c.dataPtr sCur false
  refine Entails.trans (by dsimp only [R_inv, R_call, R_l]; sep_perm : _ ⊢ A0 ∗ (A1 ∗ U22 ∗ U0 ∗ U8 ∗ S16 ∗ S20 ∗ R_l)) ?_
  refine wp_load_e (by change c.argsPtr + (BitVec.ofNat 64 effIdx <<< 4) = _; rw [bv64_shl4_ofNat]) (by simp [MemW.bytes]) ?_
  rw [decodeLE_w64_eq]; wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ A1 ∗ (A0 ∗ U22 ∗ U0 ∗ U8 ∗ S16 ∗ S20 ∗ R_l)) ?_
  refine wp_load_e (by change c.argsPtr + (BitVec.ofNat 64 effIdx <<< 4) + 8#64 = _; rw [bv64_shl4_ofNat]) (by simp [MemW.bytes]) ?_
  rw [decodeLE_w64_eq]; wp_erased_pure
  refine Entails.trans (by dsimp only [R_inv, R_call, R_l]; sep_perm : _ ⊢ U22 ∗ (U0 ∗ U8 ∗ S16 ∗ S20 ∗ R_inv)) ?_
  dsimp only [U22]
  refine wp_store_u_e (w := .w16) (addr := c.ab 0 + 22#64) (val := .int .w16 prec) rfl (congrArg (Val.int .w16) hP16) ?_
  rw [val_encodeLE_w16]; wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ U0 ∗ (U8 ∗ S16 ∗ S20 ∗ S22 ∗ R_inv)) ?_
  dsimp only [U0]
  refine wp_store_u_e (w := .w64) (addr := c.ab 0) (val := .int .w64 c.dataPtr) rfl rfl ?_
  rw [val_encodeLE_w64]; wp_erased_pure
  refine Entails.trans (by sep_perm : _ ⊢ U8 ∗ (S0 ∗ S16 ∗ S20 ∗ S22 ∗ R_inv)) ?_
  dsimp only [U8]
  refine wp_store_u_e (w := .w64) (addr := c.ab 0 + 8#64) (val := .int .w64 c.vt.vtablePtr) rfl rfl ?_
  rw [val_encodeLE_w64]
  refine Entails.trans (by dsimp only [R_inv]; sep_perm : _ ⊢ ((S0 ∗ S8 ∗ S16 ∗ S20 ∗ S22) ∗ e.res ∗ c.vt.recv c.dataPtr sCur false) ∗ R_call) ?_
  rw [formatterBytes_of_five_fields]
  have hCallPre : (ptsTo (c.ab 0) .full (formatterBytes c.dataPtr c.vt.vtablePtr flags width prec) ∗
      e.res ∗ c.vt.recv c.dataPtr sCur false) ⊢
      (fmtArgV4Spec c.vt e.res e.rel e.valPtr (c.ab 0) c.dataPtr flags width prec sCur).pre
        [.int .w64 e.valPtr, .int .w64 (c.ab 0)] := by
    dsimp only [fmtArgV4Spec]; exact pure_sepConj_intro_left rfl (by sep_perm)
  refine Entails.trans (sepConj_mono ?_ (Entails.refl _))
    (wp_callInd_e (tgt := e.fmtFn) rfl hCall fun retVals =>
      fmtArg_post_elim fun fmtPost failed s' r0 hRecFmt hRetEq hERel hR0Tr => ?_)
  · exact hCallPre
  subst hRetEq; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
  have hRejoin : (ptsTo (c.ab 0) .full fmtPost ∗ R_call ∗ e.res ∗ c.vt.recv c.dataPtr s' failed) ⊢
      (ptsTo (c.ab 0) .full fmtPost ∗ F_tpl ∗ T_suf ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr s' failed) := by
    refine Entails.trans (by dsimp only [R_call]; sep_perm : _ ⊢
      ptsTo (c.ab 0) .full fmtPost ∗ F_tpl ∗ T_suf ∗ (A0 ∗ A1 ∗ F_args) ∗ (e.res ∗ F_res) ∗ c.vt.recv c.dataPtr s' failed) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono hArgsJoin (sepConj_mono hResJoin (Entails.refl _)))))
  refine Entails.trans hRejoin ?_
  have hFlagEq := bv_res_flag_eq failed r0 hR0Tr
  cases failed
  · simp only [Bool.not_false] at hFlagEq; simp only [hFlagEq, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
    exact hCont s' (ptsTo (c.ab 0) .full fmtPost) hRecFmt (hStepOk s' hERel)
  · simp only [Bool.not_true] at hFlagEq; simp only [hFlagEq, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter; refine wp_nil_e ?_; wp_erased_term
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (c.ab 0) .full fmtPost ∗ (F_tpl ∗ T_suf) ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr s' true) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hMergeTpl (Entails.refl _))) ?_
    exact exit_block_ok c s' true (ptsTo (c.ab 0) .full fmtPost) hRecFmt (hStepFail s' hERel)

private theorem block11_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (c : FmtLoopCtx onExit ctx σ) (pref suf : List FmtPiece) (curTplPtr : BitVec 64)
    (sCur : σ) (argIdx : Nat) (e : FmtArgEntry σ)
    (op : BitVec 8) (flags : BitVec 32) (width prec pos : BitVec 16) (allocaOwn F_tpl : SepProp)
    (hValid : op &&& 0x80#8 ≠ 0#8 ∧ op ≠ 0x80#8 ∧ op ≠ 0xc0#8 ∧ op &&& 0x30#8 = 0#8)
    (hRec : allocaOwn ⊢ |==> ptsToUninit (c.ab 0) 24)
    (hTplLen : ((FmtPiece.argStatic op flags width prec pos).bytes ++ (suf.flatMap FmtPiece.bytes ++ [0x00#8])).length ≤ 2 ^ 64)
    (hAt : c.args[(if op.getLsbD 3 then pos.toNat else argIdx)]? = some e)
    (hStepFail : ∀ sOut, e.rel sCur sOut true → FmtWriteStepRel c.vt.onWrite c.args c.pieces 0 c.s0 sOut true)
    (hStepOk : ∀ sMid, e.rel sCur sMid false →
      FmtWriteStepRel c.vt.onWrite c.args (pref ++ [.argStatic op flags width prec pos]) 0 c.s0 sMid false)
    (hCall : c.envCtx.callsInd e.fmtFn (ccId_gpr 2 1)
      (fmtArgV4Spec c.vt e.res e.rel e.valPtr (c.ab 0) c.dataPtr
        (if op.getLsbD 0 then flags else defaultFmtFlags)
        (if op.getLsbD 1 then width else 0#16) (if op.getLsbD 2 then prec else 0#16) sCur))
    (hMergeTpl : (F_tpl ∗ ptsTo curTplPtr c.tdq
      ((FmtPiece.argStatic op flags width prec pos).bytes ++ (suf.flatMap FmtPiece.bytes ++ [0x00#8]))) ⊢
      ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces))
    (hCont : ∀ (sMid : σ) (allocaOwn' : SepProp),
      (allocaOwn' ⊢ |==> ptsToUninit (c.ab 0) 24) →
      FmtWriteStepRel c.vt.onWrite c.args (pref ++ [.argStatic op flags width prec pos]) 0 c.s0 sMid false →
      let nextTpl := curTplPtr + BitVec.ofNat 64 (FmtPiece.argStatic op flags width prec pos).bytes.length
      let effIdx := if op.getLsbD 3 then pos.toNat else argIdx
      (allocaOwn' ∗ (F_tpl ∗ ptsTo curTplPtr c.tdq (FmtPiece.argStatic op flags width prec pos).bytes) ∗
        ptsTo nextTpl c.tdq (suf.flatMap FmtPiece.bytes ++ [0x00#8]) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sMid false) ⊢
        c.wp 5 [.int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 nextTpl,
          .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 (effIdx + 1)), .int .w64 0x60000020#64]) :
    (allocaOwn ∗ F_tpl ∗
      ptsTo curTplPtr c.tdq ((FmtPiece.argStatic op flags width prec pos).bytes ++ (suf.flatMap FmtPiece.bytes ++ [0x00#8])) ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false) ⊢
      c.wp 11 [.int .w64 curTplPtr, .int .w64 (op.zeroExtend 64), .int .w64 c.argsPtr, .int .w64 c.dataPtr,
        .int .w64 c.vt.vtablePtr, .int .w64 (curTplPtr + 1#64), .int .w64 c.vt.writeStrFn,
        .int .w64 (BitVec.ofNat 64 argIdx), .int .w64 0x60000020#64] := by
  let p := FmtPiece.argStatic op flags width prec pos
  let b0 := if op.getLsbD 0 then leBytes32 flags else []
  let b1 := if op.getLsbD 1 then leBytes16 width else []
  let b2 := if op.getLsbD 2 then leBytes16 prec else []
  let b3 := if op.getLsbD 3 then leBytes16 pos else []
  let sufBs := suf.flatMap FmtPiece.bytes ++ [0x00#8]
  let effFl := if op.getLsbD 0 then flags else defaultFmtFlags
  let effW := if op.getLsbD 1 then width else 0#16
  let effP := if op.getLsbD 2 then prec else 0#16
  let effIdx := if op.getLsbD 3 then pos.toNat else argIdx
  have hTplLen' : (p.bytes ++ sufBs).length ≤ 2 ^ 64 := hTplLen
  have hpBytes : p.bytes = [op] ++ b0 ++ b1 ++ b2 ++ b3 := by simp [p, FmtPiece.bytes, b0, b1, b2, b3, List.append_assoc]
  have hpLen : p.bytes.length = 1 + b0.length + b1.length + b2.length + b3.length := by rw [hpBytes]; simp [List.length_append]; omega
  let p1 := curTplPtr + 1#64 + BitVec.ofNat 64 b0.length
  let p2 := p1 + BitVec.ofNat 64 b1.length
  let p3 := p2 + BitVec.ofNat 64 b2.length
  let p4 := p3 + BitVec.ofNat 64 b3.length
  have hp4Eq : p4 = curTplPtr + BitVec.ofNat 64 p.bytes.length := by
    dsimp only [p4, p3, p2, p1]; rw [hpLen]
    simp only [BitVec.add_assoc, bv64_add_ofNat]
  let P_op := ptsTo curTplPtr c.tdq [op]; let P_b0 := ptsTo (curTplPtr + 1#64) c.tdq b0
  let P_b1 := ptsTo p1 c.tdq b1; let P_b2 := ptsTo p2 c.tdq b2; let P_b3 := ptsTo p3 c.tdq b3
  let F_all := F_tpl ∗ P_op ∗ P_b0 ∗ P_b1 ∗ P_b2 ∗ P_b3; let T_suf := ptsTo p4 c.tdq sufBs
  let R_rest := allocaOwn ∗ T_suf ∗ ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false
  let State := allocaOwn ∗ F_all ∗ T_suf ∗ ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false
  have hlAll : 1 + b0.length + b1.length + b2.length + b3.length + sufBs.length ≤ 2 ^ 64 := by
    rw [List.length_append, hpLen] at hTplLen'; omega
  have hPieceSplit : ptsTo curTplPtr c.tdq (p.bytes ++ sufBs) = (P_op ∗ P_b0 ∗ P_b1 ∗ P_b2 ∗ P_b3 ∗ T_suf) := by
    rw [show p.bytes ++ sufBs = [op] ++ (b0 ++ (b1 ++ (b2 ++ (b3 ++ sufBs)))) by rw [hpBytes]; simp [List.append_assoc],
        ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
        ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]; rfl
  have hMerge4 : (F_all ∗ T_suf) ⊢ ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces) := by
    refine Entails.trans ?_ hMergeTpl; rw [hPieceSplit]; dsimp only [F_all]; sep_perm
  have hMergePiece : F_all = (F_tpl ∗ ptsTo curTplPtr c.tdq p.bytes) := by
    have hP : ptsTo curTplPtr c.tdq p.bytes = (P_op ∗ P_b0 ∗ P_b1 ∗ P_b2 ∗ P_b3) := by
      rw [hpBytes, List.append_assoc, List.append_assoc, List.append_assoc,
          ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
          ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]; rfl
    dsimp only [F_all]; rw [hP]
  have hB22 : State ⊢ c.wp 22 [.int .w64 (op.zeroExtend 64), .int .w64 (effFl.zeroExtend 64), .int .w64 (effW.zeroExtend 64),
      .int .w64 (effP.zeroExtend 64), .int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr,
      .int .w64 p4, .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 effIdx), .int .w64 0x60000020#64] := by
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [bv8_static_10 op hValid.2.2.2, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [bv8_static_20 op hValid.2.2.2, ↓reduceIte]
    exact block25_ok c pref suf p p4 sCur e effFl effW effP effIdx allocaOwn F_all hRec hAt
      hStepFail hStepOk hCall hMerge4 fun sMid ao' hR' hP' => by rw [hMergePiece, hp4Eq]; exact hCont sMid ao' hR' hP'
  have hB3 : State ⊢ (if op.getLsbD 3 then
      c.wp 21 [.int .w64 (op.zeroExtend 64), .int .w64 (effFl.zeroExtend 64), .int .w64 (effW.zeroExtend 64),
        .int .w64 (effP.zeroExtend 64), .int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr,
        .int .w64 p3, .int .w64 c.vt.writeStrFn, .int .w64 0x60000020#64]
    else c.wp 22 [.int .w64 (op.zeroExtend 64), .int .w64 (effFl.zeroExtend 64), .int .w64 (effW.zeroExtend 64),
        .int .w64 (effP.zeroExtend 64), .int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr,
        .int .w64 p3, .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 argIdx), .int .w64 0x60000020#64]) := by
    cases h3 : op.getLsbD 3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp43 : p4 = p3 := by dsimp only [p4, b3]; rw [h3]; simp
      have heff3 : effIdx = argIdx := by dsimp only [effIdx]; rw [h3]; rfl
      rwa [hp43, heff3] at hB22
    · simp only [↓reduceIte]
      have hb3 : b3 = leBytes16 pos := by dsimp only [b3]; rw [h3]; rfl
      have hp43 : p3 + 2#64 = p4 := by simp [p4, hb3]
      have heff3 : pos.zeroExtend 64 = BitVec.ofNat 64 effIdx := by
        simp only [effIdx, h3, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (by dsimp only [State, F_all, R_rest]; sep_perm : _ ⊢ P_b3 ∗ (F_tpl ∗ P_op ∗ P_b0 ∗ P_b1 ∗ P_b2 ∗ R_rest)) ?_
      dsimp only [P_b3]; rw [hb3]
      refine wp_load_e (addr := p3) rfl (by simp [MemW.bytes]) ?_
      rw [decodeLE_w16_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      rw [hp43, heff3]; refine Entails.trans ?_ hB22; dsimp only [State, F_all, P_b3, R_rest]; rw [hb3]; sep_perm
  have hB2 : State ⊢ (if op.getLsbD 2 then
      c.wp 14 [.int .w64 (op.zeroExtend 64), .int .w64 (effFl.zeroExtend 64), .int .w64 (effW.zeroExtend 64),
        .int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 p2,
        .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 argIdx), .int .w64 0x60000020#64]
    else c.wp 20 [.int .w64 (op.zeroExtend 64), .int .w64 (effFl.zeroExtend 64), .int .w64 (effW.zeroExtend 64),
        .int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 p2,
        .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 argIdx), .int .w64 0x60000020#64]) := by
    cases h2 : op.getLsbD 2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp32 : p3 = p2 := by dsimp only [p3, b2]; rw [h2]; simp
      have heff2 : effP = 0#16 := by dsimp only [effP]; rw [h2]; rfl
      wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [bv8_bit3_eq]
      cases h3 : op.getLsbD 3 <;> (simp only [h3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB3 ⊢; rw [hp32, heff2] at hB3; simpa using hB3)
    · simp only [↓reduceIte]
      have hb2 : b2 = leBytes16 prec := by dsimp only [b2]; rw [h2]; rfl
      have hp32 : p2 + 2#64 = p3 := by simp [p3, hb2]
      have heff2 : effP = prec := by dsimp only [effP]; rw [h2]; rfl
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (by dsimp only [State, F_all, R_rest]; sep_perm : _ ⊢ P_b2 ∗ (F_tpl ∗ P_op ∗ P_b0 ∗ P_b1 ∗ P_b3 ∗ R_rest)) ?_
      dsimp only [P_b2]; rw [hb2]
      refine wp_load_e (addr := p2) rfl (by simp [MemW.bytes]) ?_
      rw [decodeLE_w16_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [bv8_bit3_ne, hp32]
      cases h3 : op.getLsbD 3
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hB3 ⊢; wp_erased_enter; refine wp_nil_e ?_; wp_erased_term
        rw [heff2] at hB3; refine Entails.trans ?_ hB3; dsimp only [State, F_all, P_b2, R_rest]; rw [hb2]; sep_perm
      · simp only [h3, ↓reduceIte] at hB3 ⊢
        rw [heff2] at hB3; refine Entails.trans ?_ hB3; dsimp only [State, F_all, P_b2, R_rest]; rw [hb2]; sep_perm
  have hB1 : State ⊢ (if op.getLsbD 1 then
      c.wp 13 [.int .w64 (op.zeroExtend 64), .int .w64 (effFl.zeroExtend 64), .int .w64 c.argsPtr,
        .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 p1, .int .w64 c.vt.writeStrFn,
        .int .w64 (BitVec.ofNat 64 argIdx), .int .w64 0x60000020#64]
    else c.wp 19 [.int .w64 (op.zeroExtend 64), .int .w64 (effFl.zeroExtend 64), .int .w64 c.argsPtr,
        .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 p1, .int .w64 c.vt.writeStrFn,
        .int .w64 (BitVec.ofNat 64 argIdx), .int .w64 0x60000020#64]) := by
    cases h1 : op.getLsbD 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp21 : p2 = p1 := by dsimp only [p2, b1]; rw [h1]; simp
      have heff1 : effW = 0#16 := by dsimp only [effW]; rw [h1]; rfl
      wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [bv8_bit2_ne]
      cases h2 : op.getLsbD 2 <;> (simp only [h2, Bool.false_eq_true, ↓reduceIte] at hB2 ⊢; rw [hp21, heff1] at hB2; simpa using hB2)
    · simp only [↓reduceIte]
      have hb1 : b1 = leBytes16 width := by dsimp only [b1]; rw [h1]; rfl
      have hp21 : p1 + 2#64 = p2 := by simp [p2, hb1]
      have heff1 : effW = width := by dsimp only [effW]; rw [h1]; rfl
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (by dsimp only [State, F_all, R_rest]; sep_perm : _ ⊢ P_b1 ∗ (F_tpl ∗ P_op ∗ P_b0 ∗ P_b2 ∗ P_b3 ∗ R_rest)) ?_
      dsimp only [P_b1]; rw [hb1]
      refine wp_load_e (addr := p1) rfl (by simp [MemW.bytes]) ?_
      rw [decodeLE_w16_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [bv8_bit2_eq, hp21]
      cases h2 : op.getLsbD 2 <;>
        (simp only [h2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB2 ⊢
         rw [heff1] at hB2; refine Entails.trans ?_ hB2; dsimp only [State, F_all, P_b1, R_rest]; rw [hb1]; sep_perm)
  refine Entails.trans (by rw [hPieceSplit]; dsimp only [State, F_all]; sep_perm : _ ⊢ State) ?_
  wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [bv8_bit0_ne]
  cases h0 : op.getLsbD 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hp10 : p1 = curTplPtr + 1#64 := by dsimp only [p1, b0]; rw [h0]; simp
    have heff0 : effFl = defaultFmtFlags := by dsimp only [effFl]; rw [h0]; rfl
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [defaultFlags64_eq, bv8_bit1_eq]
    cases h1 : op.getLsbD 1 <;>
      (simp only [h1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB1 ⊢
       rw [hp10, heff0] at hB1; simpa [defaultFmtFlags] using hB1)
  · simp only [↓reduceIte]
    have hb0 : b0 = leBytes32 flags := by dsimp only [b0]; rw [h0]; rfl
    have hp10 : curTplPtr + 5#64 = p1 := by simp only [p1, hb0, AtomSep.length_leBytes32]; bv_omega
    have heff0 : effFl = flags := by dsimp only [effFl]; rw [h0]; rfl
    wp_erased_enter; wp_erased_pure
    refine Entails.trans (by dsimp only [State, F_all, R_rest]; sep_perm : _ ⊢ P_b0 ∗ (F_tpl ∗ P_op ∗ P_b1 ∗ P_b2 ∗ P_b3 ∗ R_rest)) ?_
    dsimp only [P_b0]; rw [hb0]
    refine wp_load_e (addr := curTplPtr + 1#64) rfl (by simp [MemW.bytes]) ?_
    rw [decodeLE_w32_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [bv8_bit1_ne, hp10]
    cases h1 : op.getLsbD 1 <;>
      (simp only [h1, Bool.false_eq_true, ↓reduceIte] at hB1 ⊢
       rw [heff0] at hB1; refine Entails.trans ?_ hB1; dsimp only [State, F_all, P_b0, R_rest]; rw [hb0]; sep_perm)

/-- Single-piece dispatch at Block 6 (shared by initial entry Block 2 and loop header Block 5). -/
private theorem block6_step_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (c : FmtLoopCtx onExit ctx σ) (p : FmtPiece) (pref suf : List FmtPiece)
    (curTplPtr : BitVec 64) (sCur : σ) (allocaOwn F_tpl : SepProp)
    (hSplit : c.pieces = pref ++ p :: suf)
    (hValid : FmtPiecesArgsValid c.args (p :: suf) (fmtPiecesNextArgIdx pref 0))
    (hTplUb : curTplPtr.toNat + ((p :: suf).flatMap FmtPiece.bytes ++ [0x00#8]).length ≤ 2 ^ 64)
    (hPrefRel : FmtWriteStepRel c.vt.onWrite c.args pref 0 c.s0 sCur false)
    (hRec : allocaOwn ⊢ |==> ptsToUninit (c.ab 0) 24)
    (hMerge : (F_tpl ∗ ptsTo curTplPtr c.tdq ((p :: suf).flatMap FmtPiece.bytes ++ [0x00#8])) ⊢
      ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces))
    (hNext : ∀ (sMid : σ) (allocaOwn' F_tpl' : SepProp),
      FmtWriteStepRel c.vt.onWrite c.args (pref ++ [p]) 0 c.s0 sMid false →
      (allocaOwn' ⊢ |==> ptsToUninit (c.ab 0) 24) →
      ((F_tpl' ∗ ptsTo (curTplPtr + BitVec.ofNat 64 p.bytes.length) c.tdq (suf.flatMap FmtPiece.bytes ++ [0x00#8])) ⊢
        ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces)) →
      (allocaOwn' ∗ F_tpl' ∗
        ptsTo (curTplPtr + BitVec.ofNat 64 p.bytes.length) c.tdq (suf.flatMap FmtPiece.bytes ++ [0x00#8]) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sMid false) ⊢
        c.wp 5 [.int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr,
          .int .w64 (curTplPtr + BitVec.ofNat 64 p.bytes.length), .int .w64 c.vt.writeStrFn,
          .int .w64 (BitVec.ofNat 64 (fmtPiecesNextArgIdx (pref ++ [p]) 0)), .int .w64 0x60000020#64]) :
    (allocaOwn ∗ F_tpl ∗ ptsTo curTplPtr c.tdq ((p :: suf).flatMap FmtPiece.bytes ++ [0x00#8]) ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false) ⊢
      c.wp 6 [.int .w64 curTplPtr, .int .w64 (p.firstByte.zeroExtend 64), .int .w64 c.argsPtr,
        .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 c.vt.writeStrFn,
        .int .w64 (BitVec.ofNat 64 (fmtPiecesNextArgIdx pref 0)), .int .w64 0x60000020#64] := by
  let argIdx := fmtPiecesNextArgIdx pref 0
  let sufBs := suf.flatMap FmtPiece.bytes ++ [0x00#8]
  have hRemEq : (p :: suf).flatMap FmtPiece.bytes ++ [0x00#8] = p.bytes ++ sufBs := by simp [sufBs, List.append_assoc]
  cases p with
  | litShort bs =>
    rcases hValid with ⟨⟨hLo, hHi⟩, _⟩
    have hBsUb : (curTplPtr + 1#64).toNat + bs.length ≤ 2 ^ 64 := by
      rw [hRemEq, FmtPiece.bytes] at hTplUb; simp only [List.length_append, List.length_cons] at hTplUb
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hEnd : curTplPtr + 1#64 + BitVec.ofNat 64 bs.length = curTplPtr + BitVec.ofNat 64 (FmtPiece.litShort bs).bytes.length := by
      simp only [FmtPiece.bytes, List.length_cons, BitVec.add_assoc, bv64_add_ofNat]
      exact congrArg (curTplPtr + BitVec.ofNat 64 ·) (by omega)
    have hSp : ptsTo curTplPtr c.tdq ((FmtPiece.litShort bs).bytes ++ sufBs) =
        (ptsTo curTplPtr c.tdq [BitVec.ofNat 8 bs.length] ∗ ptsTo (curTplPtr + 1#64) c.tdq bs ∗
          ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litShort bs).bytes.length) c.tdq sufBs) := by
      have hL : 1 + (bs.length + sufBs.length) ≤ 2 ^ 64 := by
        rw [hRemEq, FmtPiece.bytes] at hTplUb; simp only [List.length_append, List.length_cons] at hTplUb; omega
      rw [show (FmtPiece.litShort bs).bytes ++ sufBs = [BitVec.ofNat 8 bs.length] ++ (bs ++ sufBs) from rfl,
          ptsTo_append (bs1 := [BitVec.ofNat 8 bs.length]) (bs2 := bs ++ sufBs) (by simp; omega),
          ptsTo_append (bs1 := bs) (bs2 := sufBs) (by omega), List.length_singleton, hEnd]
    have hLenBv : (BitVec.ofNat 8 bs.length).zeroExtend 64 = BitVec.ofNat 64 bs.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bs.length < 256), Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    rw [hRemEq, hSp]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [FmtPiece.firstByte, bv8_lt128_high bs.length hHi, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter; wp_erased_pure
    let R_w := allocaOwn ∗ F_tpl ∗ ptsTo curTplPtr c.tdq [BitVec.ofNat 8 bs.length] ∗
      ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litShort bs).bytes.length) c.tdq sufBs ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args
    refine Entails.trans (by dsimp only [R_w]; sep_perm : _ ⊢ (ptsTo (curTplPtr + 1#64) c.tdq bs ∗ c.vt.recv c.dataPtr sCur false) ∗ R_w) ?_
    refine Entails.trans (sepConj_mono ?_ (Entails.refl _))
      (wp_callInd_e (tgt := c.vt.writeStrFn) rfl (c.hWriteCall (curTplPtr + 1#64) bs sCur) fun retVals =>
        writeStr_post_elim fun failed s' r0 hRetEq hWRel hR0Tr => ?_)
    · dsimp only [writeStrV4Spec, envGetList, envGet]
      refine pure_sepConj_intro_left ⟨?_, hBsUb⟩ (Entails.refl _)
      have h32 : BitVec.setWidth 64 (BitVec.ofNat 32 bs.length) = BitVec.ofNat 64 bs.length := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 32), Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
      simp [BitVec.zero_or, hLenBv, h32]
    subst hRetEq; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    have hFlag := bv_res_flag_ne failed r0 hR0Tr
    cases failed
    · simp only [hFlag, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      have hStepPtr : curTplPtr + 1#64 + (((BitVec.ofNat 8 bs.length).zeroExtend 64).truncate 32).zeroExtend 64 =
          curTplPtr + BitVec.ofNat 64 (FmtPiece.litShort bs).bytes.length := by
        have h1 : (((BitVec.ofNat 8 bs.length).zeroExtend 64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 bs.length := by
          rw [← hLenBv]; bv_solve
        rw [h1, hEnd]
      rw [show fmtPiecesNextArgIdx pref 0 = fmtPiecesNextArgIdx (pref ++ [.litShort bs]) 0 by rw [fmtPiecesNextArgIdx_append]; rfl]
      have hStepEq : curTplPtr + 1#64 + (BitVec.ofNat 8 bs.length).zeroExtend 64 =
          curTplPtr + BitVec.ofNat 64 (FmtPiece.litShort bs).bytes.length := by rw [hLenBv, hEnd]
      try rw [hStepEq]
      try rw [hStepPtr]
      refine Entails.trans (by dsimp only [R_w]; sep_perm : _ ⊢
        allocaOwn ∗ (F_tpl ∗ ptsTo curTplPtr c.tdq [BitVec.ofNat 8 bs.length] ∗ ptsTo (curTplPtr + 1#64) c.tdq bs) ∗
        ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litShort bs).bytes.length) c.tdq sufBs ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr s' false) ?_
      exact hNext s' allocaOwn (F_tpl ∗ ptsTo curTplPtr c.tdq [BitVec.ofNat 8 bs.length] ∗ ptsTo (curTplPtr + 1#64) c.tdq bs)
        (fmtWriteStepRel_trans pref [.litShort bs] 0 c.s0 sCur s' false hPrefRel (Or.inr ⟨s', hWRel, rfl, rfl⟩))
        hRec (by refine Entails.trans ?_ hMerge; rw [hRemEq, hSp]; sep_perm)
    · simp only [hFlag, ↓reduceIte]
      refine Entails.trans (by dsimp only [R_w]; sep_perm : _ ⊢
        allocaOwn ∗ (F_tpl ∗ (ptsTo curTplPtr c.tdq [BitVec.ofNat 8 bs.length] ∗ ptsTo (curTplPtr + 1#64) c.tdq bs ∗
          ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litShort bs).bytes.length) c.tdq sufBs)) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr s' true) ?_
      rw [← hSp, ← hRemEq]
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hMerge (Entails.refl _))) ?_
      exact exit_block_ok c s' true allocaOwn hRec
        (by rw [hSplit]; exact fmtWriteStepRel_trans pref (.litShort bs :: suf) 0 c.s0 sCur s' true hPrefRel (Or.inl ⟨rfl, hWRel⟩))
  | litLong bs =>
    rcases hValid with ⟨hHi, _⟩
    have hsufPos : 1 ≤ sufBs.length := by simp [sufBs]
    have hBsUb : (curTplPtr + 3#64).toNat + bs.length ≤ 2 ^ 64 := by
      rw [hRemEq, FmtPiece.bytes] at hTplUb; simp only [List.length_append, List.length_cons, AtomSep.length_leBytes16] at hTplUb
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hEnd : curTplPtr + 3#64 + BitVec.ofNat 64 bs.length = curTplPtr + BitVec.ofNat 64 (FmtPiece.litLong bs).bytes.length := by
      simp only [FmtPiece.bytes, List.length_cons, List.length_append, AtomSep.length_leBytes16,
        BitVec.add_assoc, bv64_add_ofNat]
      exact congrArg (curTplPtr + BitVec.ofNat 64 ·) (by omega)
    have hSp : ptsTo curTplPtr c.tdq ((FmtPiece.litLong bs).bytes ++ sufBs) =
        (ptsTo curTplPtr c.tdq [0x80#8] ∗ ptsTo (curTplPtr + 1#64) c.tdq (leBytes16 (BitVec.ofNat 16 bs.length)) ∗
          ptsTo (curTplPtr + 3#64) c.tdq bs ∗
          ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litLong bs).bytes.length) c.tdq sufBs) := by
      have hlAll : 3 + bs.length + sufBs.length ≤ 2 ^ 64 := by
        rw [hRemEq, FmtPiece.bytes] at hTplUb; simp only [List.length_append, List.length_cons, AtomSep.length_leBytes16] at hTplUb; omega
      have h3 : curTplPtr + 1#64 + BitVec.ofNat 64 (leBytes16 (BitVec.ofNat 16 bs.length)).length = curTplPtr + 3#64 := by
        simp only [AtomSep.length_leBytes16]; bv_omega
      rw [show (FmtPiece.litLong bs).bytes ++ sufBs = [0x80#8] ++ (leBytes16 (BitVec.ofNat 16 bs.length) ++ (bs ++ sufBs)) by simp [FmtPiece.bytes, List.append_assoc],
          ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), List.length_singleton, h3, ptsTo_append (by omega), hEnd]
    have hLenBv : (BitVec.ofNat 16 bs.length).zeroExtend 64 = BitVec.ofNat 64 bs.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bs.length < 65536), Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
    rw [hRemEq, hSp]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [FmtPiece.firstByte, show (((0x80#8 : BitVec 8).zeroExtend 64 &&& 0x80#64) != 0#64) = true by decide, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [show (((0x80#8 : BitVec 8).zeroExtend 64).truncate 32 == 0x80#32) = true by decide, ↓reduceIte]
    wp_erased_enter; wp_erased_pure
    let P_len := ptsTo (curTplPtr + 1#64) c.tdq (leBytes16 (BitVec.ofNat 16 bs.length))
    let R_w := allocaOwn ∗ F_tpl ∗ ptsTo curTplPtr c.tdq [0x80#8] ∗ P_len ∗
      ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litLong bs).bytes.length) c.tdq sufBs ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args
    refine Entails.trans (by sep_perm : _ ⊢ P_len ∗ (allocaOwn ∗ F_tpl ∗ ptsTo curTplPtr c.tdq [0x80#8] ∗
      ptsTo (curTplPtr + 3#64) c.tdq bs ∗ ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litLong bs).bytes.length) c.tdq sufBs ∗
      ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false)) ?_
    refine wp_load_e (addr := curTplPtr + 1#64) rfl (by simp [MemW.bytes]) ?_
    rw [decodeLE_w16_eq]; wp_erased_pure
    refine Entails.trans (by dsimp only [R_w]; sep_perm : _ ⊢ (ptsTo (curTplPtr + 3#64) c.tdq bs ∗ c.vt.recv c.dataPtr sCur false) ∗ R_w) ?_
    refine Entails.trans (sepConj_mono ?_ (Entails.refl _))
      (wp_callInd_e (tgt := c.vt.writeStrFn) rfl (c.hWriteCall (curTplPtr + 3#64) bs sCur) fun retVals =>
        writeStr_post_elim fun failed s' r0 hRetEq hWRel hR0Tr => ?_)
    · dsimp only [writeStrV4Spec, envGetList, envGet]
      refine pure_sepConj_intro_left ⟨by simp [BitVec.zero_or, hLenBv], hBsUb⟩ (Entails.refl _)
    subst hRetEq; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    have hFlag := bv_res_flag_ne failed r0 hR0Tr
    cases failed
    · simp only [hFlag, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      rw [hLenBv, hEnd, show fmtPiecesNextArgIdx pref 0 = fmtPiecesNextArgIdx (pref ++ [.litLong bs]) 0 by rw [fmtPiecesNextArgIdx_append]; rfl]
      let F_next := F_tpl ∗ ptsTo curTplPtr c.tdq [0x80#8] ∗ P_len ∗ ptsTo (curTplPtr + 3#64) c.tdq bs
      refine Entails.trans (by dsimp only [R_w, F_next]; sep_perm : _ ⊢
        allocaOwn ∗ F_next ∗ ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litLong bs).bytes.length) c.tdq sufBs ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr s' false) ?_
      exact hNext s' allocaOwn F_next
        (fmtWriteStepRel_trans pref [.litLong bs] 0 c.s0 sCur s' false hPrefRel (Or.inr ⟨s', hWRel, rfl, rfl⟩))
        hRec (by refine Entails.trans ?_ hMerge; rw [hRemEq, hSp]; dsimp only [F_next]; sep_perm)
    · simp only [hFlag, ↓reduceIte]
      refine Entails.trans (by dsimp only [R_w]; sep_perm : _ ⊢
        allocaOwn ∗ (F_tpl ∗ (ptsTo curTplPtr c.tdq [0x80#8] ∗ P_len ∗ ptsTo (curTplPtr + 3#64) c.tdq bs ∗
          ptsTo (curTplPtr + BitVec.ofNat 64 (FmtPiece.litLong bs).bytes.length) c.tdq sufBs)) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr s' true) ?_
      rw [← hSp, ← hRemEq]
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hMerge (Entails.refl _))) ?_
      exact exit_block_ok c s' true allocaOwn hRec
        (by rw [hSplit]; exact fmtWriteStepRel_trans pref (.litLong bs :: suf) 0 c.s0 sCur s' true hPrefRel (Or.inl ⟨rfl, hWRel⟩))
  | argDefault =>
    rcases hValid with ⟨hIdxLt, _⟩
    have hAt : c.args[argIdx]? = some (c.args[argIdx]'hIdxLt) := List.getElem?_eq_getElem hIdxLt
    let e := c.args[argIdx]'hIdxLt
    have hSp : ptsTo curTplPtr c.tdq ((FmtPiece.argDefault).bytes ++ sufBs) =
        (ptsTo curTplPtr c.tdq [0xc0#8] ∗ ptsTo (curTplPtr + 1#64) c.tdq sufBs) :=
      ptsTo_append (bs1 := [0xc0#8]) (bs2 := sufBs) (by rw [hRemEq, FmtPiece.bytes] at hTplUb; simp at hTplUb ⊢; omega)
    obtain ⟨F_args, hArgsSplit, hArgsJoin⟩ := fmtArgsTable_focus c.argsPtr c.adq c.args argIdx e c.hArgsLen hAt
    obtain ⟨F_res, hResSplit, hResJoin⟩ := fmtArgsRes_focus c.args argIdx e hAt
    have hCallE := c.hArgCall pref suf .argDefault hSplit (Or.inl rfl) e hAt sCur hPrefRel
    rw [hRemEq, hSp]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [FmtPiece.firstByte, show (((0xc0#8 : BitVec 8).zeroExtend 64 &&& 0x80#64) != 0#64) = true by decide, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [show (((0xc0#8 : BitVec 8).zeroExtend 64).truncate 32 == 0x80#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [show (((0xc0#8 : BitVec 8).zeroExtend 64).truncate 32 == 0xc0#32) = true by decide, ↓reduceIte]
    let A0 := ptsTo (c.argsPtr + BitVec.ofNat 64 (16 * argIdx)) c.adq (leBytes64 e.valPtr)
    let A1 := ptsTo (c.argsPtr + BitVec.ofNat 64 (16 * argIdx) + 8#64) c.adq (leBytes64 e.fmtFn)
    let R_call := F_tpl ∗ ptsTo curTplPtr c.tdq [0xc0#8] ∗ ptsTo (curTplPtr + 1#64) c.tdq sufBs ∗ A0 ∗ A1 ∗ F_args ∗ F_res
    let R_b3 := R_call ∗ e.res ∗ c.vt.recv c.dataPtr sCur false
    refine Entails.trans (by
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono hArgsSplit (sepConj_mono hResSplit (Entails.refl _)))))) ?_
      dsimp only [R_b3, R_call]; sep_perm : _ ⊢ allocaOwn ∗ R_b3) ?_
    wp_erased_enter; wp_erased_pure
    let U0 := ptsToUninit (c.ab 0) 8; let U16 := ptsToUninit (c.ab 0 + 16#64) 8
    let S8 := ptsTo (c.ab 0 + 8#64) .full (leBytes64 c.vt.vtablePtr)
    let S16 := ptsTo (c.ab 0 + 16#64) .full (leBytes64 0x60000020#64)
    let S0 := ptsTo (c.ab 0) .full (leBytes64 c.dataPtr)
    have hBupd3 : (allocaOwn ∗ R_b3) ⊢ |==> (ptsToUninit (c.ab 0 + 8#64) 8 ∗ (U16 ∗ U0 ∗ R_b3)) := by
      refine Entails.trans (sepConj_mono hRec (Entails.refl _)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      rw [uninit24_split_three]; sep_perm
    refine wp_store_bupd_e (addr := c.ab 0 + 8#64) (val := .int .w64 c.vt.vtablePtr) rfl rfl hBupd3 ?_
    rw [val_encodeLE_w64]; wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢ U16 ∗ (U0 ∗ S8 ∗ R_b3)) ?_
    dsimp only [U16]
    refine wp_store_u_e (w := .w64) (addr := c.ab 0 + 16#64) (val := .int .w64 0x60000020#64) (BitVec.add_assoc (c.ab 0) 8#64 8#64) rfl ?_
    rw [val_encodeLE_w64]; wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢ U0 ∗ (S8 ∗ S16 ∗ R_b3)) ?_
    dsimp only [U0]
    refine wp_store_u_e (w := .w64) (addr := c.ab 0) (val := .int .w64 c.dataPtr) rfl rfl ?_
    rw [val_encodeLE_w64]
    let R_l := F_tpl ∗ ptsTo curTplPtr c.tdq [0xc0#8] ∗ ptsTo (curTplPtr + 1#64) c.tdq sufBs ∗ F_args ∗ F_res ∗ e.res ∗ c.vt.recv c.dataPtr sCur false
    refine Entails.trans (by dsimp only [R_b3, R_call, R_l]; sep_perm : _ ⊢ A0 ∗ (A1 ∗ S0 ∗ S8 ∗ S16 ∗ R_l)) ?_
    refine wp_load_e (by change c.argsPtr + (BitVec.ofNat 64 argIdx <<< 4) = _; rw [bv64_shl4_ofNat]) (by simp [MemW.bytes]) ?_
    rw [decodeLE_w64_eq]; wp_erased_pure
    refine Entails.trans (by sep_perm : _ ⊢ A1 ∗ (A0 ∗ S0 ∗ S8 ∗ S16 ∗ R_l)) ?_
    refine wp_load_e (by change c.argsPtr + (BitVec.ofNat 64 argIdx <<< 4) + 8#64 = _; rw [bv64_shl4_ofNat]) (by simp [MemW.bytes]) ?_
    rw [decodeLE_w64_eq]
    refine Entails.trans (by dsimp only [R_call, R_l]; sep_perm : _ ⊢ ((S0 ∗ S8 ∗ S16) ∗ e.res ∗ c.vt.recv c.dataPtr sCur false) ∗ R_call) ?_
    rw [formatterBytes_of_three_u64]
    have hPre : (ptsTo (c.ab 0) .full (formatterBytes c.dataPtr c.vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
        e.res ∗ c.vt.recv c.dataPtr sCur false) ⊢
        (fmtArgV4Spec c.vt e.res e.rel e.valPtr (c.ab 0) c.dataPtr defaultFmtFlags 0#16 0#16 sCur).pre
          [.int .w64 e.valPtr, .int .w64 (c.ab 0)] := by
      dsimp only [fmtArgV4Spec]; exact pure_sepConj_intro_left rfl (by sep_perm)
    refine Entails.trans (sepConj_mono ?_ (Entails.refl _))
      (wp_callInd_e (tgt := e.fmtFn) rfl hCallE fun retVals =>
        fmtArg_post_elim fun fmtPost failed s' r0 hRecFmt hRetEq hERel hR0Tr => ?_)
    · exact hPre
    subst hRetEq; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    have hFlag := bv_res_flag_ne failed r0 hR0Tr
    have hERelAt : fmtArgRelAt c.args argIdx sCur s' failed := by rw [fmtArgRelAt_of_getElem? c.args argIdx e hAt]; exact hERel
    cases failed
    · simp only [hFlag, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat,
          show argIdx + 1 = fmtPiecesNextArgIdx (pref ++ [.argDefault]) 0 by rw [fmtPiecesNextArgIdx_append]; rfl]
      refine Entails.trans (by dsimp only [R_call]; sep_perm : _ ⊢
        ptsTo (c.ab 0) .full fmtPost ∗ (F_tpl ∗ ptsTo curTplPtr c.tdq [0xc0#8]) ∗
        ptsTo (curTplPtr + 1#64) c.tdq sufBs ∗ (A0 ∗ A1 ∗ F_args) ∗ (e.res ∗ F_res) ∗ c.vt.recv c.dataPtr s' false) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (sepConj_mono hArgsJoin (sepConj_mono hResJoin (Entails.refl _)))))) ?_
      exact hNext s' (ptsTo (c.ab 0) .full fmtPost) (F_tpl ∗ ptsTo curTplPtr c.tdq [0xc0#8])
        (fmtWriteStepRel_trans pref [.argDefault] 0 c.s0 sCur s' false hPrefRel (Or.inr ⟨s', hERelAt, rfl, rfl⟩))
        hRecFmt (by refine Entails.trans ?_ hMerge; rw [hRemEq, hSp]; sep_perm)
    · simp only [hFlag, ↓reduceIte]
      refine Entails.trans (by dsimp only [R_call]; sep_perm : _ ⊢
        ptsTo (c.ab 0) .full fmtPost ∗ (F_tpl ∗ (ptsTo curTplPtr c.tdq [0xc0#8] ∗ ptsTo (curTplPtr + 1#64) c.tdq sufBs)) ∗
        (A0 ∗ A1 ∗ F_args) ∗ (e.res ∗ F_res) ∗ c.vt.recv c.dataPtr s' true) ?_
      rw [← hSp, ← hRemEq]
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hMerge
        (sepConj_mono hArgsJoin (sepConj_mono hResJoin (Entails.refl _))))) ?_
      exact exit_block_ok c s' true (ptsTo (c.ab 0) .full fmtPost) hRecFmt
        (by rw [hSplit]; exact fmtWriteStepRel_trans pref (.argDefault :: suf) 0 c.s0 sCur s' true hPrefRel (Or.inl ⟨rfl, hERelAt⟩))
  | argStatic op flags width prec pos =>
    rcases hValid with ⟨hOpValid, hIdxLt, _⟩
    let effIdx := if op.getLsbD 3 then pos.toNat else argIdx
    have hAt : c.args[effIdx]? = some (c.args[effIdx]'hIdxLt) := List.getElem?_eq_getElem hIdxLt
    let e := c.args[effIdx]'hIdxLt; let pSt := FmtPiece.argStatic op flags width prec pos
    rw [hRemEq]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [FmtPiece.firstByte, bv8_high_ne op hOpValid.1, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [bv8_ne_80_32 op hOpValid.2.1, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [bv8_ne_c0_32 op hOpValid.2.2.1, Bool.false_eq_true, ↓reduceIte]
    have hCallE := c.hArgCall pref suf pSt hSplit (Or.inr ⟨op, flags, width, prec, pos, rfl⟩) e hAt sCur hPrefRel
    refine block11_ok c pref suf curTplPtr sCur argIdx e op flags width prec pos allocaOwn F_tpl
      hOpValid hRec (by rw [hRemEq] at hTplUb; exact Nat.le_trans (Nat.le_add_left _ _) hTplUb) hAt ?_ ?_ hCallE (by simpa [hRemEq] using hMerge) ?_
    · intro sOut hER; rw [hSplit]
      exact fmtWriteStepRel_trans pref (pSt :: suf) 0 c.s0 sCur sOut true hPrefRel
        (Or.inl ⟨rfl, by rw [fmtArgRelAt_of_getElem? c.args effIdx e hAt]; exact hER⟩)
    · intro sMid hER
      exact fmtWriteStepRel_trans pref [pSt] 0 c.s0 sCur sMid false hPrefRel
        (Or.inr ⟨sMid, by rw [fmtArgRelAt_of_getElem? c.args effIdx e hAt]; exact hER, rfl, rfl⟩)
    · intro sMid allocaOwn' hRec' hPref'
      dsimp only
      rw [show (if op.getLsbD 3 then pos.toNat else argIdx) + 1 = fmtPiecesNextArgIdx (pref ++ [pSt]) 0 by rw [fmtPiecesNextArgIdx_append]; rfl]
      exact hNext sMid allocaOwn' (F_tpl ∗ ptsTo curTplPtr c.tdq pSt.bytes) hPref' hRec' (by
        have hl : pSt.bytes.length + sufBs.length ≤ 2 ^ 64 := by dsimp only [pSt]; rw [hRemEq, List.length_append] at hTplUb; omega
        refine Entails.trans (by sep_perm : _ ⊢ F_tpl ∗ (ptsTo curTplPtr c.tdq pSt.bytes ∗
          ptsTo (curTplPtr + BitVec.ofNat 64 pSt.bytes.length) c.tdq sufBs)) ?_
        rw [← ptsTo_append hl, ← hRemEq]; exact hMerge)

/-- Block 5 loop induction over remaining template pieces `rem`. -/
private theorem block5_loop_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (c : FmtLoopCtx onExit ctx σ) :
    ∀ (rem pref : List FmtPiece) (curTplPtr : BitVec 64) (sCur : σ) (allocaOwn F_tpl : SepProp),
      c.pieces = pref ++ rem →
      FmtPiecesArgsValid c.args rem (fmtPiecesNextArgIdx pref 0) →
      curTplPtr.toNat + (rem.flatMap FmtPiece.bytes ++ [0x00#8]).length ≤ 2 ^ 64 →
      FmtWriteStepRel c.vt.onWrite c.args pref 0 c.s0 sCur false →
      (allocaOwn ⊢ |==> ptsToUninit (c.ab 0) 24) →
      ((F_tpl ∗ ptsTo curTplPtr c.tdq (rem.flatMap FmtPiece.bytes ++ [0x00#8])) ⊢
        ptsTo c.templatePtr c.tdq (fmtTemplateBytes c.pieces)) →
      (allocaOwn ∗ F_tpl ∗ ptsTo curTplPtr c.tdq (rem.flatMap FmtPiece.bytes ++ [0x00#8]) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false) ⊢
        c.wp 5 [.int .w64 c.argsPtr, .int .w64 c.dataPtr, .int .w64 c.vt.vtablePtr, .int .w64 curTplPtr,
          .int .w64 c.vt.writeStrFn, .int .w64 (BitVec.ofNat 64 (fmtPiecesNextArgIdx pref 0)), .int .w64 0x60000020#64]
  | [], pref, curTplPtr, sCur, allocaOwn, F_tpl, hSplit, _, _, hPrefRel, hRec, hMerge => by
      wp_erased_enter
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo curTplPtr c.tdq [0x00#8] ∗
        (allocaOwn ∗ F_tpl ∗ ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false)) ?_
      refine wp_load_e (addr := curTplPtr) rfl rfl ?_
      rw [decodeLE_w8_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      rw [ite_eq_left (by decide)]
      refine Entails.trans (by sep_perm : _ ⊢ allocaOwn ∗ (F_tpl ∗ ptsTo curTplPtr c.tdq [0x00#8]) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hMerge (Entails.refl _))) ?_
      exact exit_block_ok c sCur false allocaOwn hRec (by rw [hSplit, List.append_nil]; exact hPrefRel)
  | p :: suf, pref, curTplPtr, sCur, allocaOwn, F_tpl, hSplit, hValid, hTplUb, hPrefRel, hRec, hMerge => by
      obtain ⟨⟨tailBs, hSp0, hNz32⟩, hSufUb, hSufValid⟩ := firstByte_split hValid hTplUb
      rw [hSp0]; wp_erased_enter
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo curTplPtr c.tdq [p.firstByte] ∗
        (allocaOwn ∗ F_tpl ∗ ptsTo (curTplPtr + 1#64) c.tdq tailBs ∗
          ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false)) ?_
      refine wp_load_e (addr := curTplPtr) rfl rfl ?_
      rw [decodeLE_w8_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      rw [BitVec.zero_or]
      refine Entails.trans (by sep_perm : _ ⊢ allocaOwn ∗ F_tpl ∗
        (ptsTo curTplPtr c.tdq [p.firstByte] ∗ ptsTo (curTplPtr + 1#64) c.tdq tailBs) ∗
        ptsTo c.argsPtr c.adq (fmtArgsTableBytes c.args) ∗ fmtArgsRes c.args ∗ c.vt.recv c.dataPtr sCur false) ?_
      rw [← hSp0]
      exact block6_step_ok c p pref suf curTplPtr sCur allocaOwn F_tpl hSplit hValid hTplUb hPrefRel hRec hMerge
        fun sMid ao' F' hPref' hRec' hMerge' =>
          block5_loop_ok c suf (pref ++ [p]) (curTplPtr + BitVec.ofNat 64 p.bytes.length) sMid ao' F'
            (by simpa [List.append_assoc] using hSplit) hSufValid hSufUb hPref' hRec' hMerge'

/-! ## 3. Master General Template Theorems (`fmt_write_pieces_*`) -/

public section

theorem fmt_write_pieces_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat)
    (pieces : List FmtPiece) (args : List (FmtArgEntry σ))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr : BitVec 64) (adq : Dfrac) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fns : FmtPiecesCallbacksOk vt argStackNeed pieces args dataPtr s) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx (fmtWritePiecesSpec vt argStackNeed pieces args dataPtr templatePtr tdq argsPtr adq s) := by
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun fnPtr cc spec =>
      (cc = ccId_gpr 3 1 ∧ fnPtr = vt.writeStrFn ∧
        ∃ (strPtr : BitVec 64) (bs : List (BitVec 8)) (s' : σ), spec = writeStrV4Spec vt dataPtr strPtr tdq bs s') ∨
      (cc = ccId_gpr 2 1 ∧ ∃ (pref suf : List FmtPiece) (p : FmtPiece),
        pieces = pref ++ p :: suf ∧ (p = .argDefault ∨ ∃ op fl w pr pos, p = .argStatic op fl w pr pos) ∧
        ∃ (e : FmtArgEntry σ), args[p.effArgIdx (fmtPiecesNextArgIdx pref 0)]? = some e ∧ fnPtr = e.fmtFn ∧
          ∃ (sCur : σ) (fmtPtr : BitVec 64), FmtWriteStepRel vt.onWrite args pref 0 s sCur false ∧
            fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
            spec = fmtArgV4Spec vt e.res e.rel e.valPtr fmtPtr dataPtr p.effFlags p.effWidth p.effPrec sCur)
  }
  have hCallsWriteStr : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 vt.stackNeed .sysv = some sig → envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
    intro sig fnPtr spec hSig hInd
    rcases hInd with ⟨_, rfl, strPtr, bs, s', rfl⟩ | ⟨hcc, _⟩
    · refine Bridges.fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
        (vt.hwrite_str dataPtr strPtr tdq bs s')
      · dsimp only [writeStrV4Spec, fmtWriteStrSpec]
        refine pure_sepConj_elim_left fun ⟨hArgs, hUb⟩ => ?_
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _ at hArgs
        injection hArgs with h0 h12; injection h0 with _ hx0
        injection h12 with h1 h2; injection h1 with _ hx1; injection h2 with h2' _; injection h2' with _ hx2
        exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hUb⟩ (Entails.refl _)
      · dsimp only [writeStrV4Spec, fmtWriteStrSpec]
        refine sepConj_mono (Entails.refl _) (sepExists_mono fun failed => sepExists_mono fun sOut => ?_)
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
        exact pure_sepConj_elim_left fun ⟨hW, hTr⟩ => pure_sepConj_intro_left ⟨rfl, hW, hTr⟩ (Entails.refl _)
    · exfalso; simp [ccId_gpr] at hcc
  have hCallsArg : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 argStackNeed .sysv = some sig → envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
    intro sig fnPtr spec hSig hInd
    rcases hInd with ⟨hcc, _⟩ | ⟨_, pref, suf, p, hSp, hPh, e, hAt, rfl, sCur, fmtPtr, hRel, hAl, hUb, rfl⟩
    · exfalso; simp [ccId_gpr] at hcc
    · refine Bridges.fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
        (hfmt_fns pref suf p hSp hPh e hAt sCur hRel fmtPtr hAl hUb)
      · dsimp only [fmtArgV4Spec, fmtArgRelSpec]
        refine pure_sepConj_elim_left fun hArgs => ?_
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _ at hArgs
        injection hArgs with h0 h1; injection h0 with _ hx0; injection h1 with h1' _; injection h1' with _ hx1
        exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)
      · dsimp only [fmtArgV4Spec, fmtArgRelSpec]
        refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepExists_mono fun failed => sepExists_mono fun sOut => ?_))
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
        exact pure_sepConj_elim_left fun ⟨hR, hTr⟩ => pure_sepConj_intro_left ⟨rfl, hR, hTr⟩ (Entails.refl _)
  have hLower := fmtWrite_lower_l2 (onExit := onExit) pl ctx envCtx argStackNeed vt.stackNeed hcode hCallsArg hCallsWriteStr
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 4 1
    pre := fun argsV =>
      ⌜argsV = [.int .w64 dataPtr, .int .w64 vt.vtablePtr, .int .w64 templatePtr, .int .w64 argsPtr] ∧
        argsPtr &&& 1#64 = 0#64 ∧ FmtPiecesArgsValid args pieces 0 ∧ args.length < 2 ^ 60⌝ ∗
      ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo templatePtr tdq (fmtTemplateBytes pieces) ∗
      ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false
    post := fun _ rs =>
      ptsTo templatePtr tdq (fmtTemplateBytes pieces) ∗ ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ, ∃ₛ r0 : BitVec 64,
        ⌜rs = [.int .w64 r0] ∧ FmtWriteStepRel vt.onWrite args pieces 0 s s' failed ∧
          r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed
  }
  refine abiCallOk_inject_ctx vt.hvtable_slot ?_
  refine Bridges.abiCallOk_of_abiLowerSoundTermNoTpidrMod16_conseq (v4Spec := v4Spec)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hLower (fun argsV ab hMod16 => ?_)
  · dsimp only [fmtWritePiecesSpec, v4Spec]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
        argsPtr &&& 1#64 = 0#64 ∧ FmtPiecesArgsValid args pieces 0 ∧ args.length < 2 ^ 60⌝ ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo templatePtr tdq (fmtTemplateBytes pieces) ∗ ptsTo argsPtr adq (fmtArgsTableBytes args) ∗
        fmtArgsRes args ∗ vt.recv dataPtr s false)) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hEven, hVal, hALen⟩ => ?_
    have hRead : readCallConvArgs cc4_1 rb =
        [.int .w64 dataPtr, .int .w64 vt.vtablePtr, .int .w64 templatePtr, .int .w64 argsPtr] := by
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x3] = _
      rw [hx0, hx1, hx2, hx3]
    exact pure_sepConj_intro_left ⟨hRead, hEven, hVal, hALen⟩ (Entails.refl _)
  · dsimp only [fmtWritePiecesSpec, v4Spec]
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepExists_mono fun failed => sepExists_mono fun s' => sepExists_elim fun r0 => ?_)))
    refine pure_sepConj_elim_left fun ⟨hRet, hRel, hTr⟩ => ?_
    change [Val.int .w64 rb'.x0] = [.int .w64 r0] at hRet
    injection hRet with h0 _; injection h0 with _ hr0; subst hr0
    exact pure_sepConj_intro_left ⟨hRel, hTr⟩ (Entails.refl _)
  · dsimp only [v4Spec, fmtWrite_l2]; rw [allocaRes_singleton]
    let R_entry := ptsToUninit (ab 0) 24 ∗ ptsTo templatePtr tdq (fmtTemplateBytes pieces) ∗
      ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false ∗ emp
    refine Entails.trans (by dsimp only [R_entry]; sep_perm : _ ⊢
      ⌜argsV = [.int .w64 dataPtr, .int .w64 vt.vtablePtr, .int .w64 templatePtr, .int .w64 argsPtr] ∧
        argsPtr &&& 1#64 = 0#64 ∧ FmtPiecesArgsValid args pieces 0 ∧ args.length < 2 ^ 60⌝ ∗
      ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ R_entry) ?_
    refine pure_sepConj_elim_left fun ⟨hArgsV, hEven, hVal, hALen⟩ => pure_sepConj_elim_left fun hAbUb => ?_
    subst hArgsV
    refine Entails.trans (by dsimp only [R_entry]; sep_perm : _ ⊢
      ptsTo templatePtr tdq (fmtTemplateBytes pieces) ∗ (ptsToUninit (ab 0) 24 ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false ∗ emp)) ?_
    refine Entails.trans (sepConj_mono (ptsTo_extract_va (by unfold fmtTemplateBytes; simp)) (Entails.refl _)) ?_
    refine Entails.trans (by dsimp only [R_entry]; sep_perm : _ ⊢
      ⌜templatePtr.toNat + (fmtTemplateBytes pieces).length ≤ USER_VA_LIMIT⌝ ∗ R_entry) (pure_sepConj_elim_left fun hTplVa => ?_)
    have hAbAl : (ab 0).toNat % 8 = 0 := by have hm := hMod16 0; simp at hm; omega
    have hTplUb : templatePtr.toNat + (fmtTemplateBytes pieces).length ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hTplVa; omega
    let c : FmtLoopCtx onExit ctx σ := {
      vt, envCtx, ab, hAbUb, pieces, args, dataPtr, templatePtr, tdq, argsPtr, adq, s0 := s, hArgsLen := hALen,
      hWriteCall := fun strPtr bs s' => Or.inl ⟨rfl, rfl, strPtr, bs, s', rfl⟩,
      hArgCall := fun pref suf p hSp hPh e hAt sCur hRel =>
        Or.inr ⟨rfl, pref, suf, p, hSp, hPh, e, hAt, rfl, sCur, ab 0, hRel, hAbAl, hAbUb, rfl⟩
    }
    dsimp only [wpFnTerm]
    wp_erased_enter; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
    simp only [BitVec.zero_or, hEven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases pieces with
    | nil =>
      dsimp only [R_entry]; wp_erased_enter
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo templatePtr tdq [0x00#8] ∗
        (ptsToUninit (ab 0) 24 ∗ ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false ∗ emp)) ?_
      refine wp_load_e (addr := templatePtr) rfl rfl ?_
      rw [decodeLE_w8_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      rw [ite_eq_left (by decide)]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 24 ∗ ptsTo templatePtr tdq [0x00#8] ∗
          ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false) ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp)) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _)) (Entails.trans (Entails.of_eq (sepConj_emp _)) ?_)
      exact exit_block_ok c s false (ptsToUninit (ab 0) 24) (bupd_intro _) ⟨rfl, rfl⟩
    | cons p0 rest =>
      obtain ⟨⟨tail0, hSp0, hFbNz32⟩, hSufUb, hSufValid⟩ := firstByte_split (pref := []) hVal hTplUb
      dsimp only [R_entry, fmtTemplateBytes]; rw [hSp0]; wp_erased_enter
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo templatePtr tdq [p0.firstByte] ∗
        (ptsToUninit (ab 0) 24 ∗ ptsTo (templatePtr + 1#64) tdq tail0 ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
          ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false ∗ emp)) ?_
      refine wp_load_e (addr := templatePtr) rfl rfl ?_
      rw [decodeLE_w8_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        (ptsToUninit (ab 0) 24 ∗ ptsTo templatePtr tdq [p0.firstByte] ∗ ptsTo (templatePtr + 1#64) tdq tail0 ∗
          ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false ∗ emp)) ?_
      refine wp_load_e (addr := vt.vtablePtr + 0x18#64) rfl (by simp [MemW.bytes]) ?_
      rw [decodeLE_w64_eq]; wp_erased_pure; refine wp_nil_e ?_; wp_erased_term; rw [defaultFlags64_eq]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0) 24 ∗ emp ∗ (ptsTo templatePtr tdq [p0.firstByte] ∗ ptsTo (templatePtr + 1#64) tdq tail0) ∗
          ptsTo argsPtr adq (fmtArgsTableBytes args) ∗ fmtArgsRes args ∗ vt.recv dataPtr s false) ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn)) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _)) (Entails.trans (Entails.of_eq (sepConj_emp _)) ?_)
      rw [← hSp0]
      exact block6_step_ok c p0 [] rest templatePtr s (ptsToUninit (ab 0) 24) emp rfl hVal hTplUb
        ⟨rfl, rfl⟩ (bupd_intro _) (Entails.of_eq (emp_sepConj _))
        fun sMid ao' F' hPref' hRec' hMerge' =>
          block5_loop_ok c rest [p0] (templatePtr + BitVec.ofNat 64 p0.bytes.length) sMid ao' F'
            rfl hSufValid hSufUb hPref' hRec' hMerge'

/-- Symbol-level proof of `fmtWritePiecesSpec` for `_RNvNtCs2kXltWtc1W_4core3fmt5write`. -/
theorem fmt_write_pieces_sym_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat)
    (pieces : List FmtPiece) (args : List (FmtArgEntry σ))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr : BitVec 64) (adq : Dfrac) (s : σ)
    (hsym : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fns : FmtPiecesCallbacksOk vt argStackNeed pieces args dataPtr s) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
      ctx (fmtWritePiecesSpec vt argStackNeed pieces args dataPtr templatePtr tdq argsPtr adq s) := by
  rw [hsym]; exact fmt_write_pieces_atom_ok onExit pl ctx vt argStackNeed pieces args dataPtr templatePtr tdq argsPtr adq s hcode hfmt_fns

/-! ## 4. Specialization 1: Single-Argument Static & Zero-Padded Templates -/

/-- AAPCS64 specification for `core::fmt::write` on a single static-option placeholder template
    `[op, flags?, width?, prec?, 0x00]` (with `op &&& 0x80 ≠ 0`, `op ≠ 0x80`, `op ≠ 0xc0`, `op &&& 0x38 = 0`). -/
@[expose] def fmtWriteOneStaticSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argRel : σ → σ → Bool → Prop)
    (op : BitVec 8) (flags : BitVec 32) (width prec : BitVec 16)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      argsPtr &&& 1#64 = 0#64 ∧
      op &&& 0x80#8 ≠ 0#8 ∧ op ≠ 0x80#8 ∧ op ≠ 0xc0#8 ∧ op &&& 0x38#8 = 0#8⌝ ∗
    ptsTo templatePtr tdq ((FmtPiece.argStatic op flags width prec 0#16).bytes ++ [0x00#8]) ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq ((FmtPiece.argStatic op flags width prec 0#16).bytes ++ [0x00#8]) ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜argRel s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtWriteOneStaticSpec

theorem fmt_write_one_static_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argRel : σ → σ → Bool → Prop)
    (op : BitVec 8) (flags : BitVec 32) (width prec : BitVec 16)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (fmtArgRelSpec vt argStackNeed argRes argRel valPtr fmtPtr dataPtr
          (if op.getLsbD 0 then flags else defaultFmtFlags)
          (if op.getLsbD 1 then width else 0#16)
          (if op.getLsbD 2 then prec else 0#16) s)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx (fmtWriteOneStaticSpec vt argStackNeed argRes argRel op flags width prec
        dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  let p := FmtPiece.argStatic op flags width prec 0#16
  let e : FmtArgEntry σ := { valPtr, fmtFn, res := argRes, rel := argRel }
  have hcb : FmtPiecesCallbacksOk vt argStackNeed [p] [e] dataPtr s := by
    intro pref suf p' hSp _ e' hAt sCur hPref fmtPtr hAl hUb
    cases pref with
    | nil =>
      simp at hSp; rcases hSp with ⟨rfl, rfl⟩; rcases hPref with ⟨_, rfl⟩
      have he0 : e' = e := by cases h3 : op.getLsbD 3 <;> simp [p, FmtPiece.effArgIdx, fmtPiecesNextArgIdx, h3] at hAt <;> exact hAt.symm
      subst he0; simpa [p, FmtPiece.effFlags, FmtPiece.effWidth, FmtPiece.effPrec, e] using hfmt_fn fmtPtr hAl hUb
    | cons _ pref' => cases pref' <;> simp at hSp
  have hBase := fmt_write_pieces_atom_ok onExit pl ctx vt argStackNeed [p] [e] dataPtr templatePtr tdq argsPtr adq s hcode hcb
  refine AbiCallOk.conseq (spec := fmtWritePiecesSpec vt argStackNeed [p] [e] dataPtr templatePtr tdq argsPtr adq s)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hBase
  · dsimp only [fmtWriteOneStaticSpec, fmtWritePiecesSpec, fmtTemplateBytes, fmtArgsTableBytes, fmtArgsRes, e]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hEv, h80, hN80, hNC0, h38⟩ => ?_
    have h30 : op &&& 0x30#8 = 0#8 := by bv_solve
    have hVal : FmtPiecesArgsValid [e] [p] 0 := by simp [FmtPiecesArgsValid, p, h80, hN80, hNC0, h30]
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hEv, hVal, by simp⟩ ?_
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (by sep_perm)
  · dsimp only [fmtWriteOneStaticSpec, fmtWritePiecesSpec, fmtTemplateBytes, fmtArgsTableBytes, fmtArgsRes, e]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sepConj_emp]
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepExists_mono fun failed => sepExists_mono fun s' => ?_)))
    refine pure_sepConj_elim_left fun ⟨hStep, hTr⟩ => ?_
    have hArgR : argRel s s' failed := by
      rcases hStep with ⟨rfl, h1⟩ | ⟨sm, h1, rfl, rfl⟩ <;>
        (cases h3 : op.getLsbD 3 <;> simp [fmtArgRelAt, h3] at h1 <;> exact h1)
    exact pure_sepConj_intro_left ⟨hArgR, hTr⟩ (Entails.refl _)

theorem fmt_write_one_static_sym_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argRel : σ → σ → Bool → Prop)
    (op : BitVec 8) (flags : BitVec 32) (width prec : BitVec 16)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hsym : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (fmtArgRelSpec vt argStackNeed argRes argRel valPtr fmtPtr dataPtr
          (if op.getLsbD 0 then flags else defaultFmtFlags)
          (if op.getLsbD 1 then width else 0#16)
          (if op.getLsbD 2 then prec else 0#16) s)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
      ctx (fmtWriteOneStaticSpec vt argStackNeed argRes argRel op flags width prec
        dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  rw [hsym]; exact fmt_write_one_static_atom_ok onExit pl ctx vt argStackNeed argRes argRel op flags width prec
    dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s hcode hfmt_fn

/-- Convenience specification for a 1-arg static flags+width (e.g. zero-padded `{:0Wo}` / `{:0Wx}`)
    template `[op] ++ leBytes32 flags ++ leBytes16 width ++ [0x00#8]` (covering both `op = 0x83#8`
    and `op = 0xc3#8`, or any `op` with `op &&& 0x80 ≠ 0`, `op &&& 0x3f = 0x03`). -/
@[expose] def fmtWriteZeroPadSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argRel : σ → σ → Bool → Prop)
    (op : BitVec 8) (flags : BitVec 32) (width : BitVec 16)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      argsPtr &&& 1#64 = 0#64 ∧ op &&& 0x80#8 ≠ 0#8 ∧ op &&& 0x3f#8 = 0x03#8⌝ ∗
    ptsTo templatePtr tdq (op :: (leBytes32 flags ++ leBytes16 width ++ [0x00#8])) ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq (op :: (leBytes32 flags ++ leBytes16 width ++ [0x00#8])) ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜argRel s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtWriteZeroPadSpec

theorem fmt_write_zero_pad_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argRel : σ → σ → Bool → Prop)
    (op : BitVec 8) (flags : BitVec 32) (width : BitVec 16)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hop : op &&& 0x80#8 ≠ 0#8 ∧ op &&& 0x3f#8 = 0x03#8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (fmtArgRelSpec vt argStackNeed argRes argRel valPtr fmtPtr dataPtr flags width 0#16 s)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx (fmtWriteZeroPadSpec vt argStackNeed argRes argRel op flags width
        dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  have hb0 : op.getLsbD 0 = true := by have := hop.2; bv_solve
  have hb1 : op.getLsbD 1 = true := by have := hop.2; bv_solve
  have hb2 : op.getLsbD 2 = false := by have := hop.2; bv_solve
  have hb3 : op.getLsbD 3 = false := by have := hop.2; bv_solve
  have hBytes : (FmtPiece.argStatic op flags width 0#16 0#16).bytes ++ [0x00#8] =
      op :: (leBytes32 flags ++ leBytes16 width ++ [0x00#8]) := by
    dsimp only [FmtPiece.bytes]; rw [hb0, hb1, hb2, hb3]; simp [List.append_assoc]
  have hBase := fmt_write_one_static_atom_ok onExit pl ctx vt argStackNeed argRes argRel
    op flags width 0#16 dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s hcode
    (fun fmtPtr hAl hUb => by simpa [hb0, hb1, hb2] using hfmt_fn fmtPtr hAl hUb)
  refine AbiCallOk.conseq (spec := fmtWriteOneStaticSpec vt argStackNeed argRes argRel op flags width 0#16
      dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hBase
  · dsimp only [fmtWriteZeroPadSpec, fmtWriteOneStaticSpec]; rw [hBytes]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hEv, h80, h3f⟩ => ?_
    have hN80 : op ≠ 0x80#8 := by intro he; rw [he] at h3f; cases h3f
    have hNC0 : op ≠ 0xc0#8 := by intro he; rw [he] at h3f; cases h3f
    have h38 : op &&& 0x38#8 = 0#8 := by
      have hm : op &&& 0x38#8 = (op &&& 0x3f#8) &&& 0x38#8 := by bv_solve
      rw [hm, h3f]; decide
    exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hEv, h80, hN80, hNC0, h38⟩ (Entails.refl _)
  · dsimp only [fmtWriteZeroPadSpec, fmtWriteOneStaticSpec]; rw [hBytes]; exact Entails.refl _

theorem fmt_write_zero_pad_sym_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argRel : σ → σ → Bool → Prop)
    (op : BitVec 8) (flags : BitVec 32) (width : BitVec 16)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hop : op &&& 0x80#8 ≠ 0#8 ∧ op &&& 0x3f#8 = 0x03#8)
    (hsym : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (fmtArgRelSpec vt argStackNeed argRes argRel valPtr fmtPtr dataPtr flags width 0#16 s)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
      ctx (fmtWriteZeroPadSpec vt argStackNeed argRes argRel op flags width
        dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  rw [hsym]; exact fmt_write_zero_pad_atom_ok onExit pl ctx vt argStackNeed argRes argRel op flags width
    dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s hop hcode hfmt_fn

/-! ## 5. Specialization 2: Single-Argument `lit0 + {} + lit1` Templates -/

/-- State-transition relation for writing an optional literal (`lit = []` is a no-op). -/
@[expose] def FmtWriteOptLitRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (lit : List (BitVec 8)) (s s_out : σ) (failed : Bool) : Prop :=
  if lit.isEmpty then failed = false ∧ s_out = s else onWrite s lit s_out failed

/-- State-transition relation for `lit0 + {} + lit1`. -/
@[expose] def FmtWriteLitArgLitRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (lit0 : List (BitVec 8)) (argRel : σ → σ → Bool → Prop) (lit1 : List (BitVec 8))
    (s s_out : σ) (failed : Bool) : Prop :=
  (failed = true ∧ FmtWriteOptLitRel onWrite lit0 s s_out true) ∨
  ∃ s1 : σ, FmtWriteOptLitRel onWrite lit0 s s1 false ∧
    ((failed = true ∧ argRel s1 s_out true) ∨
     ∃ s2 : σ, argRel s1 s2 false ∧ FmtWriteOptLitRel onWrite lit1 s2 s_out failed)

private theorem fmtWriteOptLitRel_append {σ : Type} {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    (toBytes : σ → List (BitVec 8))
    (hWrite : ∀ s bs s' failed, onWrite s bs s' failed → failed = false ∧ toBytes s' = toBytes s ++ bs)
    (l : List (BitVec 8)) (a b : σ) (f : Bool) (ho : FmtWriteOptLitRel onWrite l a b f) :
    f = false ∧ toBytes b = toBytes a ++ l := by
  unfold FmtWriteOptLitRel at ho
  cases hl : l.isEmpty
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at ho; exact hWrite _ _ _ _ ho
  · simp only [hl, ↓reduceIte] at ho; rcases ho with ⟨rfl, rfl⟩; simp [List.isEmpty_iff.mp hl]

theorem FmtWriteLitArgLitRel_append {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop} {argRel : σ → σ → Bool → Prop}
    (toBytes : σ → List (BitVec 8)) (lit0 argBytes lit1 : List (BitVec 8))
    (hWrite : ∀ s bs s' failed, onWrite s bs s' failed → failed = false ∧ toBytes s' = toBytes s ++ bs)
    (hArg : ∀ s s' failed, argRel s s' failed → failed = false ∧ toBytes s' = toBytes s ++ argBytes)
    (s s_out : σ) (failed : Bool) (h : FmtWriteLitArgLitRel onWrite lit0 argRel lit1 s s_out failed) :
    failed = false ∧ toBytes s_out = toBytes s ++ lit0 ++ argBytes ++ lit1 := by
  rcases h with ⟨rfl, h0⟩ | ⟨s1, h0, ⟨rfl, ha⟩ | ⟨s2, ha, h1⟩⟩
  · cases (fmtWriteOptLitRel_append toBytes hWrite _ _ _ _ h0).1
  · cases (hArg _ _ _ ha).1
  · have ⟨_, hb0⟩ := fmtWriteOptLitRel_append toBytes hWrite _ _ _ _ h0
    have ⟨_, hba⟩ := hArg _ _ _ ha
    have ⟨hf, hb1⟩ := fmtWriteOptLitRel_append toBytes hWrite _ _ _ _ h1
    exact ⟨hf, by rw [hb1, hba, hb0]⟩

/-- AAPCS64 specification for `core::fmt::write` on a 1-arg `lit0 + {} + lit1` template
    (where `lit0` and `lit1` may each be empty, short `< 128`, or long `< 65536`). -/
@[expose] def fmtWriteLitArgLitSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (lit0 : List (BitVec 8)) (argRel : σ → σ → Bool → Prop) (lit1 : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      argsPtr &&& 1#64 = 0#64 ∧ lit0.length < 65536 ∧ lit1.length < 65536⌝ ∗
    ptsTo templatePtr tdq (fmtLitBytes lit0 ++ [0xc0#8] ++ fmtLitBytes lit1 ++ [0x00#8]) ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq (fmtLitBytes lit0 ++ [0xc0#8] ++ fmtLitBytes lit1 ++ [0x00#8]) ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteLitArgLitRel vt.onWrite lit0 argRel lit1 s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtWriteLitArgLitSpec

private theorem fmtLitPieces_valid {σ : Type} (args : List (FmtArgEntry σ))
    (lit : List (BitVec 8)) (hlen : lit.length < 65536) (rest : List FmtPiece) (idx : Nat)
    (hRest : FmtPiecesArgsValid args rest idx) :
    FmtPiecesArgsValid args (fmtLitPieces lit ++ rest) idx := by
  unfold fmtLitPieces
  cases hEmp : lit.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hPos : 1 ≤ lit.length := by cases lit with | nil => simp at hEmp | cons _ _ => simp
    split
    · rename_i h128; exact ⟨⟨hPos, h128⟩, hRest⟩
    · exact ⟨hlen, hRest⟩
  · simpa using hRest

private theorem fmtLitPieces_nextArgIdx (lit : List (BitVec 8)) (idx : Nat) :
    fmtPiecesNextArgIdx (fmtLitPieces lit) idx = idx := by
  unfold fmtLitPieces; cases lit.isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · split <;> rfl
  · rfl

private theorem fmtLitPieces_stepRel_iff {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop) (args : List (FmtArgEntry σ))
    (lit : List (BitVec 8)) (idx : Nat) (s s_out : σ) (failed : Bool) :
    FmtWriteStepRel onWrite args (fmtLitPieces lit) idx s s_out failed ↔
      FmtWriteOptLitRel onWrite lit s s_out failed := by
  unfold fmtLitPieces FmtWriteOptLitRel
  cases lit.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [FmtWriteStepRel]; constructor
      · rintro (⟨rfl, h⟩ | ⟨sm, h, rfl, rfl⟩) <;> exact h
      · intro h; cases failed; exact Or.inr ⟨s_out, h, rfl, rfl⟩; exact Or.inl ⟨rfl, h⟩
    · simp only [FmtWriteStepRel]; constructor
      · rintro (⟨rfl, h⟩ | ⟨sm, h, rfl, rfl⟩) <;> exact h
      · intro h; cases failed; exact Or.inr ⟨s_out, h, rfl, rfl⟩; exact Or.inl ⟨rfl, h⟩
  · simp [FmtWriteStepRel]

private theorem fmtLitPieces_stepRel_append {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop) (args : List (FmtArgEntry σ))
    (lit : List (BitVec 8)) (rest : List FmtPiece) (idx : Nat) (s s_out : σ) (failed : Bool) :
    FmtWriteStepRel onWrite args (fmtLitPieces lit ++ rest) idx s s_out failed ↔
      ((failed = true ∧ FmtWriteOptLitRel onWrite lit s s_out true) ∨
        ∃ s1 : σ, FmtWriteOptLitRel onWrite lit s s1 false ∧
          FmtWriteStepRel onWrite args rest idx s1 s_out failed) := by
  unfold fmtLitPieces FmtWriteOptLitRel
  cases lit.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp [FmtWriteStepRel]
  · simp

private theorem fmtLitPieces_cases (lit : List (BitVec 8)) :
    fmtLitPieces lit = [] ∨ ∃ x : FmtPiece, fmtLitPieces lit = [x] ∧
      (x = .litShort lit ∨ x = .litLong lit) := by
  unfold fmtLitPieces
  cases lit.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]; split
    · exact Or.inr ⟨.litShort lit, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨.litLong lit, rfl, Or.inr rfl⟩
  · exact Or.inl (by simp)

private theorem split_lit_end {lit : List (BitVec 8)} {pref suf : List FmtPiece} {p : FmtPiece}
    (hp : p = .argDefault ∨ ∃ op fl w pr pos, p = .argStatic op fl w pr pos)
    (h : fmtLitPieces lit = pref ++ p :: suf) : False := by
  rcases fmtLitPieces_cases lit with he | ⟨x, hx, hxl⟩
  · rw [he] at h; cases pref <;> simp at h
  · rw [hx] at h; cases pref with
    | nil => simp at h; rcases h with ⟨rfl, _⟩; rcases hxl with rfl | rfl <;> rcases hp with h' | ⟨_, _, _, _, _, h'⟩ <;> cases h'
    | cons _ pref' => cases pref' <;> simp at h

private theorem split_lit_arg {lit : List (BitVec 8)} {rest pref suf : List FmtPiece} {p : FmtPiece}
    (hp : p = .argDefault ∨ ∃ op fl w pr pos, p = .argStatic op fl w pr pos)
    (h : fmtLitPieces lit ++ .argDefault :: rest = pref ++ p :: suf) :
    (pref = fmtLitPieces lit ∧ p = .argDefault ∧ suf = rest) ∨
    ∃ pref', pref = fmtLitPieces lit ++ .argDefault :: pref' ∧ rest = pref' ++ p :: suf := by
  rcases fmtLitPieces_cases lit with he | ⟨x, hx, hxl⟩
  · rw [he, List.nil_append] at h; cases pref with
    | nil => simp at h; exact Or.inl ⟨by rw [he], h.1.symm, h.2.symm⟩
    | cons a pref' => simp at h; rcases h with ⟨rfl, hr⟩; exact Or.inr ⟨pref', by rw [he]; rfl, hr⟩
  · rw [hx, List.singleton_append] at h; cases pref with
    | nil => simp at h; rcases h with ⟨rfl, _⟩; rcases hxl with rfl | rfl <;> rcases hp with h' | ⟨_, _, _, _, _, h'⟩ <;> cases h'
    | cons a pref1 =>
      simp at h; rcases h with ⟨rfl, h1⟩; cases pref1 with
      | nil => simp at h1; exact Or.inl ⟨by rw [hx], h1.1.symm, h1.2.symm⟩
      | cons b pref' => simp at h1; rcases h1 with ⟨rfl, hr⟩; exact Or.inr ⟨pref', by rw [hx]; rfl, hr⟩

theorem fmt_write_lit_arg_lit_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (lit0 : List (BitVec 8)) (argRel : σ → σ → Bool → Prop) (lit1 : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (s1 : σ), FmtWriteOptLitRel vt.onWrite lit0 s s1 false →
      ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (fmtArgRelSpec vt argStackNeed argRes argRel valPtr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 s1)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx (fmtWriteLitArgLitSpec vt argStackNeed argRes lit0 argRel lit1
        dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  let pieces := fmtLitPieces lit0 ++ [.argDefault] ++ fmtLitPieces lit1
  let e : FmtArgEntry σ := { valPtr, fmtFn, res := argRes, rel := argRel }
  have hTplEq : fmtTemplateBytes pieces = fmtLitBytes lit0 ++ [0xc0#8] ++ fmtLitBytes lit1 ++ [0x00#8] := by
    simp [pieces, fmtTemplateBytes, fmtLitBytes, FmtPiece.bytes, List.flatMap_append, List.append_assoc]
  have hcb : FmtPiecesCallbacksOk vt argStackNeed pieces [e] dataPtr s := by
    intro pref suf p hSp hPh e' hAt sCur hPref fmtPtr hAl hUb
    dsimp only [pieces] at hSp; rw [List.append_assoc, List.singleton_append] at hSp
    rcases split_lit_arg hPh hSp with ⟨rfl, rfl, _⟩ | ⟨_, _, hEnd⟩
    · rw [fmtLitPieces_nextArgIdx] at hAt; simp only [FmtPiece.effArgIdx, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
      simpa [FmtPiece.effFlags, FmtPiece.effWidth, FmtPiece.effPrec, e] using
        hfmt_fn sCur ((fmtLitPieces_stepRel_iff _ _ _ _ _ _ _).mp hPref) fmtPtr hAl hUb
    · exact False.elim (split_lit_end hPh hEnd)
  have hBase := fmt_write_pieces_atom_ok onExit pl ctx vt argStackNeed pieces [e] dataPtr templatePtr tdq argsPtr adq s hcode hcb
  refine AbiCallOk.conseq (spec := fmtWritePiecesSpec vt argStackNeed pieces [e] dataPtr templatePtr tdq argsPtr adq s)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hBase
  · dsimp only [fmtWriteLitArgLitSpec, fmtWritePiecesSpec, fmtArgsTableBytes, fmtArgsRes, e]
    rw [hTplEq]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hEv, hl0, hl1⟩ => ?_
    have hVal : FmtPiecesArgsValid [e] pieces 0 := by
      dsimp only [pieces]; rw [List.append_assoc]
      exact fmtLitPieces_valid [e] lit0 hl0 _ 0 ⟨by simp, by simpa using fmtLitPieces_valid [e] lit1 hl1 [] 1 trivial⟩
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hEv, hVal, by simp⟩ ?_
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (by sep_perm)
  · dsimp only [fmtWriteLitArgLitSpec, fmtWritePiecesSpec, fmtArgsTableBytes, fmtArgsRes, e]
    rw [hTplEq]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sepConj_emp]
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepExists_mono fun failed => sepExists_mono fun s' => ?_)))
    refine pure_sepConj_elim_left fun ⟨hStep, hTr⟩ => ?_
    have hRel : FmtWriteLitArgLitRel vt.onWrite lit0 argRel lit1 s s' failed := by
      dsimp only [pieces] at hStep; rw [List.append_assoc] at hStep
      rcases (fmtLitPieces_stepRel_append vt.onWrite [e] lit0 (.argDefault :: fmtLitPieces lit1) 0 s s' failed).mp hStep with
        ⟨rfl, h0⟩ | ⟨s1, h0, ⟨rfl, hf⟩ | ⟨s2, ha, hr⟩⟩
      · exact Or.inl ⟨rfl, h0⟩
      · exact Or.inr ⟨s1, h0, Or.inl ⟨rfl, by simpa [fmtArgRelAt, e] using hf⟩⟩
      · exact Or.inr ⟨s1, h0, Or.inr ⟨s2, by simpa [fmtArgRelAt, e] using ha, (fmtLitPieces_stepRel_iff _ _ _ _ _ _ _).mp hr⟩⟩
    exact pure_sepConj_intro_left ⟨hRel, hTr⟩ (Entails.refl _)

theorem fmt_write_lit_arg_lit_sym_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (lit0 : List (BitVec 8)) (argRel : σ → σ → Bool → Prop) (lit1 : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hsym : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (s1 : σ), FmtWriteOptLitRel vt.onWrite lit0 s s1 false →
      ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx
        (fmtArgRelSpec vt argStackNeed argRes argRel valPtr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 s1)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
      ctx (fmtWriteLitArgLitSpec vt argStackNeed argRes lit0 argRel lit1
        dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  rw [hsym]; exact fmt_write_lit_arg_lit_atom_ok onExit pl ctx vt argStackNeed argRes lit0 argRel lit1
    dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s hcode hfmt_fn

/-! ## 6. Specialization 3: Two-Argument `lit0 + {} + lit1 + {} + lit2` Templates -/

/-- State-transition relation for `lit0 + {} + lit1 + {} + lit2`. -/
@[expose] def FmtWriteTwoArgRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (lit0 : List (BitVec 8)) (argRel0 : σ → σ → Bool → Prop)
    (lit1 : List (BitVec 8)) (argRel1 : σ → σ → Bool → Prop)
    (lit2 : List (BitVec 8)) (s s_out : σ) (failed : Bool) : Prop :=
  (failed = true ∧ FmtWriteOptLitRel onWrite lit0 s s_out true) ∨
  ∃ s1 : σ, FmtWriteOptLitRel onWrite lit0 s s1 false ∧
    ((failed = true ∧ argRel0 s1 s_out true) ∨
     ∃ s2 : σ, argRel0 s1 s2 false ∧
       FmtWriteLitArgLitRel onWrite lit1 argRel1 lit2 s2 s_out failed)

theorem FmtWriteTwoArgRel_append {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop} {argRel0 argRel1 : σ → σ → Bool → Prop}
    (toBytes : σ → List (BitVec 8)) (lit0 arg0Bytes lit1 arg1Bytes lit2 : List (BitVec 8))
    (hWrite : ∀ s bs s' failed, onWrite s bs s' failed → failed = false ∧ toBytes s' = toBytes s ++ bs)
    (hArg0 : ∀ s s' failed, argRel0 s s' failed → failed = false ∧ toBytes s' = toBytes s ++ arg0Bytes)
    (hArg1 : ∀ s s' failed, argRel1 s s' failed → failed = false ∧ toBytes s' = toBytes s ++ arg1Bytes)
    (s s_out : σ) (failed : Bool)
    (h : FmtWriteTwoArgRel onWrite lit0 argRel0 lit1 argRel1 lit2 s s_out failed) :
    failed = false ∧ toBytes s_out = toBytes s ++ lit0 ++ arg0Bytes ++ lit1 ++ arg1Bytes ++ lit2 := by
  rcases h with ⟨rfl, h0⟩ | ⟨s1, h0, ⟨rfl, ha0⟩ | ⟨s2, ha0, hrest⟩⟩
  · cases (fmtWriteOptLitRel_append toBytes hWrite _ _ _ _ h0).1
  · cases (hArg0 _ _ _ ha0).1
  · have ⟨_, hb0⟩ := fmtWriteOptLitRel_append toBytes hWrite _ _ _ _ h0
    have ⟨_, hba0⟩ := hArg0 _ _ _ ha0
    have ⟨hf, hbr⟩ := FmtWriteLitArgLitRel_append toBytes lit1 arg1Bytes lit2 hWrite hArg1 s2 s_out failed hrest
    exact ⟨hf, by rw [hbr, hba0, hb0]⟩

/-- AAPCS64 specification for `core::fmt::write` on a 2-arg `lit0 + {} + lit1 + {} + lit2` template. -/
@[expose] def fmtWriteTwoArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes0 argRes1 : SepProp)
    (lit0 : List (BitVec 8)) (argRel0 : σ → σ → Bool → Prop)
    (lit1 : List (BitVec 8)) (argRel1 : σ → σ → Bool → Prop) (lit2 : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr val0Ptr fmt0Fn val1Ptr fmt1Fn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      argsPtr &&& 1#64 = 0#64 ∧ lit0.length < 65536 ∧ lit1.length < 65536 ∧ lit2.length < 65536⌝ ∗
    ptsTo templatePtr tdq
      (fmtLitBytes lit0 ++ [0xc0#8] ++ fmtLitBytes lit1 ++ [0xc0#8] ++ fmtLitBytes lit2 ++ [0x00#8]) ∗
    ptsTo argsPtr adq (leBytes64 val0Ptr ++ leBytes64 fmt0Fn ++ (leBytes64 val1Ptr ++ leBytes64 fmt1Fn)) ∗
    argRes0 ∗ argRes1 ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq
      (fmtLitBytes lit0 ++ [0xc0#8] ++ fmtLitBytes lit1 ++ [0xc0#8] ++ fmtLitBytes lit2 ++ [0x00#8]) ∗
    ptsTo argsPtr adq (leBytes64 val0Ptr ++ leBytes64 fmt0Fn ++ (leBytes64 val1Ptr ++ leBytes64 fmt1Fn)) ∗
    argRes0 ∗ argRes1 ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteTwoArgRel vt.onWrite lit0 argRel0 lit1 argRel1 lit2 s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtWriteTwoArgSpec

theorem fmt_write_two_arg_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes0 argRes1 : SepProp)
    (lit0 : List (BitVec 8)) (argRel0 : σ → σ → Bool → Prop)
    (lit1 : List (BitVec 8)) (argRel1 : σ → σ → Bool → Prop) (lit2 : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr val0Ptr fmt0Fn val1Ptr fmt1Fn : BitVec 64) (adq : Dfrac) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt0 : ∀ (s1 : σ), FmtWriteOptLitRel vt.onWrite lit0 s s1 false →
      ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmt0Fn ctx
        (fmtArgRelSpec vt argStackNeed argRes0 argRel0 val0Ptr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 s1))
    (hfmt1 : ∀ (s3 : σ),
      (∃ s1 s2 : σ, FmtWriteOptLitRel vt.onWrite lit0 s s1 false ∧
        argRel0 s1 s2 false ∧ FmtWriteOptLitRel vt.onWrite lit1 s2 s3 false) →
      ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmt1Fn ctx
        (fmtArgRelSpec vt argStackNeed argRes1 argRel1 val1Ptr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 s3)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx (fmtWriteTwoArgSpec vt argStackNeed argRes0 argRes1 lit0 argRel0 lit1 argRel1 lit2
        dataPtr templatePtr tdq argsPtr val0Ptr fmt0Fn val1Ptr fmt1Fn adq s) := by
  let pieces := fmtLitPieces lit0 ++ [.argDefault] ++ fmtLitPieces lit1 ++ [.argDefault] ++ fmtLitPieces lit2
  let e0 : FmtArgEntry σ := { valPtr := val0Ptr, fmtFn := fmt0Fn, res := argRes0, rel := argRel0 }
  let e1 : FmtArgEntry σ := { valPtr := val1Ptr, fmtFn := fmt1Fn, res := argRes1, rel := argRel1 }
  have hTplEq : fmtTemplateBytes pieces =
      fmtLitBytes lit0 ++ [0xc0#8] ++ fmtLitBytes lit1 ++ [0xc0#8] ++ fmtLitBytes lit2 ++ [0x00#8] := by
    simp [pieces, fmtTemplateBytes, fmtLitBytes, FmtPiece.bytes, List.flatMap_append, List.append_assoc]
  have hcb : FmtPiecesCallbacksOk vt argStackNeed pieces [e0, e1] dataPtr s := by
    intro pref suf p hSp hPh e' hAt sCur hPref fmtPtr hAl hUb
    have hSp' : fmtLitPieces lit0 ++ .argDefault :: (fmtLitPieces lit1 ++ .argDefault :: fmtLitPieces lit2) = pref ++ p :: suf := by
      simpa [pieces, List.append_assoc] using hSp
    rcases split_lit_arg hPh hSp' with ⟨rfl, rfl, _⟩ | ⟨pref1, rfl, hRest⟩
    · rw [fmtLitPieces_nextArgIdx] at hAt; simp only [FmtPiece.effArgIdx, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
      simpa [FmtPiece.effFlags, FmtPiece.effWidth, FmtPiece.effPrec, e0] using
        hfmt0 sCur ((fmtLitPieces_stepRel_iff _ _ _ _ _ _ _).mp hPref) fmtPtr hAl hUb
    · rcases split_lit_arg hPh hRest with ⟨rfl, rfl, _⟩ | ⟨_, _, hEnd⟩
      · have hIdx1 : fmtPiecesNextArgIdx (fmtLitPieces lit0 ++ .argDefault :: fmtLitPieces lit1) 0 = 1 := by
          rw [fmtPiecesNextArgIdx_append, fmtLitPieces_nextArgIdx, fmtPiecesNextArgIdx, FmtPiece.nextArgIdx, fmtLitPieces_nextArgIdx]
        rw [hIdx1] at hAt; simp only [FmtPiece.effArgIdx, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAt; subst hAt
        have hReach : ∃ s1 s2 : σ, FmtWriteOptLitRel vt.onWrite lit0 s s1 false ∧
            argRel0 s1 s2 false ∧ FmtWriteOptLitRel vt.onWrite lit1 s2 sCur false := by
          rcases (fmtLitPieces_stepRel_append vt.onWrite [e0, e1] lit0 (.argDefault :: fmtLitPieces lit1) 0 s sCur false).mp hPref with
            ⟨hc, _⟩ | ⟨s1, hs1, ⟨hc, _⟩ | ⟨s2, hs2, hrest⟩⟩
          · cases hc
          · cases hc
          · exact ⟨s1, s2, hs1, by simpa [fmtArgRelAt, e0] using hs2, (fmtLitPieces_stepRel_iff _ _ _ _ _ _ _).mp hrest⟩
        simpa [FmtPiece.effFlags, FmtPiece.effWidth, FmtPiece.effPrec, e1] using hfmt1 sCur hReach fmtPtr hAl hUb
      · exact False.elim (split_lit_end hPh hEnd)
  have hBase := fmt_write_pieces_atom_ok onExit pl ctx vt argStackNeed pieces [e0, e1] dataPtr templatePtr tdq argsPtr adq s hcode hcb
  refine AbiCallOk.conseq (spec := fmtWritePiecesSpec vt argStackNeed pieces [e0, e1] dataPtr templatePtr tdq argsPtr adq s)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) hBase
  · dsimp only [fmtWriteTwoArgSpec, fmtWritePiecesSpec, fmtArgsTableBytes, fmtArgsRes, e0, e1]
    rw [hTplEq]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hEv, hl0, hl1, hl2⟩ => ?_
    have hVal : FmtPiecesArgsValid [e0, e1] pieces 0 := by
      dsimp only [pieces]; simp only [List.append_assoc]
      exact fmtLitPieces_valid [e0, e1] lit0 hl0 _ 0
        ⟨by simp, fmtLitPieces_valid [e0, e1] lit1 hl1 _ 1 ⟨by simp, by simpa using fmtLitPieces_valid [e0, e1] lit2 hl2 [] 2 trivial⟩⟩
    refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hEv, hVal, by simp⟩ ?_
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (by sep_perm)
  · dsimp only [fmtWriteTwoArgSpec, fmtWritePiecesSpec, fmtArgsTableBytes, fmtArgsRes, e0, e1]
    rw [hTplEq]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sepConj_emp]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo templatePtr tdq (fmtLitBytes lit0 ++ [0xc0#8] ++ fmtLitBytes lit1 ++ [0xc0#8] ++ fmtLitBytes lit2 ++ [0x00#8]) ∗
      ptsTo argsPtr adq (leBytes64 val0Ptr ++ leBytes64 fmt0Fn ++ (leBytes64 val1Ptr ++ leBytes64 fmt1Fn)) ∗
      argRes0 ∗ argRes1 ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜FmtWriteStepRel vt.onWrite [e0, e1] pieces 0 s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepExists_mono fun failed => sepExists_mono fun s' => ?_))))
    refine pure_sepConj_elim_left fun ⟨hStep, hTr⟩ => ?_
    have hRel : FmtWriteTwoArgRel vt.onWrite lit0 argRel0 lit1 argRel1 lit2 s s' failed := by
      dsimp only [pieces] at hStep; simp only [List.append_assoc] at hStep
      rcases (fmtLitPieces_stepRel_append vt.onWrite [e0, e1] lit0 (.argDefault :: (fmtLitPieces lit1 ++ .argDefault :: fmtLitPieces lit2)) 0 s s' failed).mp hStep with
        ⟨rfl, h0⟩ | ⟨s1, h0, ⟨rfl, hf0⟩ | ⟨s2, ha0, hrest⟩⟩
      · exact Or.inl ⟨rfl, h0⟩
      · exact Or.inr ⟨s1, h0, Or.inl ⟨rfl, by simpa [fmtArgRelAt, e0] using hf0⟩⟩
      · refine Or.inr ⟨s1, h0, Or.inr ⟨s2, by simpa [fmtArgRelAt, e0] using ha0, ?_⟩⟩
        rcases (fmtLitPieces_stepRel_append vt.onWrite [e0, e1] lit1 (.argDefault :: fmtLitPieces lit2) 1 s2 s' failed).mp hrest with
          ⟨rfl, h1'⟩ | ⟨s3, h1', ⟨rfl, hf1⟩ | ⟨s4, ha1, h2'⟩⟩
        · exact Or.inl ⟨rfl, h1'⟩
        · exact Or.inr ⟨s3, h1', Or.inl ⟨rfl, by simpa [fmtArgRelAt, e1] using hf1⟩⟩
        · exact Or.inr ⟨s3, h1', Or.inr ⟨s4, by simpa [fmtArgRelAt, e1] using ha1, (fmtLitPieces_stepRel_iff _ _ _ _ _ _ _).mp h2'⟩⟩
    exact pure_sepConj_intro_left ⟨hRel, hTr⟩ (Entails.refl _)

theorem fmt_write_two_arg_sym_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    {σ : Type} (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes0 argRes1 : SepProp)
    (lit0 : List (BitVec 8)) (argRel0 : σ → σ → Bool → Prop)
    (lit1 : List (BitVec 8)) (argRel1 : σ → σ → Bool → Prop) (lit2 : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr val0Ptr fmt0Fn val1Ptr fmt1Fn : BitVec 64) (adq : Dfrac) (s : σ)
    (hsym : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt0 : ∀ (s1 : σ), FmtWriteOptLitRel vt.onWrite lit0 s s1 false →
      ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmt0Fn ctx
        (fmtArgRelSpec vt argStackNeed argRes0 argRel0 val0Ptr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 s1))
    (hfmt1 : ∀ (s3 : σ),
      (∃ s1 s2 : σ, FmtWriteOptLitRel vt.onWrite lit0 s s1 false ∧
        argRel0 s1 s2 false ∧ FmtWriteOptLitRel vt.onWrite lit1 s2 s3 false) →
      ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmt1Fn ctx
        (fmtArgRelSpec vt argStackNeed argRes1 argRel1 val1Ptr fmtPtr dataPtr defaultFmtFlags 0#16 0#16 s3)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write")
      ctx (fmtWriteTwoArgSpec vt argStackNeed argRes0 argRes1 lit0 argRel0 lit1 argRel1 lit2
        dataPtr templatePtr tdq argsPtr val0Ptr fmt0Fn val1Ptr fmt1Fn adq s) := by
  rw [hsym]; exact fmt_write_two_arg_atom_ok onExit pl ctx vt argStackNeed argRes0 argRes1 lit0 argRel0 lit1 argRel1 lit2
    dataPtr templatePtr tdq argsPtr val0Ptr fmt0Fn val1Ptr fmt1Fn adq s hcode hfmt0 hfmt1

end

end VerifiedLibraries.RustStd
