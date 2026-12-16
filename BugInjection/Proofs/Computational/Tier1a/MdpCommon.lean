/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Focus
public meta import Lean
public meta import ProofLib
public meta import ProofLib.VDec.IR.Focus
public meta import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeClone0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
public import LibsignalBinary.Proofs.Cli.RatchetClone0
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.RatchetDrop1
public import LibsignalBinary.Proofs.Cli.RatchetDrop3
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
public import LibsignalBinary.Proofs.Cli.SmallClonePool1
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.StoresDropSpe
public import BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer

/-!
# Shared Tactics & Combinators for `message_decrypt_prekey` Mutant Proofs (`MdpCommon`)

Factors out repeated proof machinery shared across `Bug33DecryptPrekey*`,
`WeakStateDecryptPrekey*`, and `WeakStatePrev*`:
1. `sym_uninit_split`, `sym_reclaim`, and `sym_regs`: proof-producing
   `AtomSep.Reaches` tactics replacing manual uninit-split, reclaim, and
   `regs_eq_of_fields` boilerplate.
2. Shared `leBytes*`/`word*`/`ptsTo` splitting helpers and pure lenses.
3. Shared sub-atom, BLR-call (`reaches_mdp_blr`), runtime/drop-glue/vtable
   projectors (`vt_slot_*_of_vt`, `mdp_drop_glue_*_ok`, `mdp_cond_dealloc`,
   `exit_mdp_to`).
4. Half-borrow `PreKeyRecord` helpers and `SessionStructure`/`SessionRecord`/
   `PreKeySignalMessage` packers, clone budgets, and outer-wrapper helpers.
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048

namespace BugInjection.Proofs.Computational.Tier1a.MdpCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng hiding mallocPhysCost_le_linear
open VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairHeapAfter kemKeyPairOpt
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom dropGlueProcessPrekeyImplNoopSpec
  handshakeDecryptPrekeyAtom handshakeDropGlueChainAtom
  handshakeDropGlueSessionStructureAtom handshakeDropGlueSpeAtom
  handshakeDropGlueSpeJtAtom messageDecryptPrekeyClosureAtom
  pack_rustVecU8Own_full_exact reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ProtoChainCloneBounded ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (exit_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  ptsToU32_regIds_eq regIdWord
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs regs_eq_of_fields sepImp_mp_swap split_ptsTo_word32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  split_ptsTo_word16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  ptsToU64_pair_eq pure_eq_emp reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots dropChainAtom
  dropSessionStructureAtom mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2
open LibsignalBinary.Proofs.Cli.SmallClonePool1
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open LibsignalBinary.Proofs.Cli.StoresDrop1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec handshake_drop_glue_spe_val_raw_ok
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer

/-! ## 1. Pure Plumbing & Tactics (`sym_uninit_split`, `sym_reclaim`, `sym_regs`) -/

theorem mdp_sepConj_left_comm (A B C : SepProp) : A ∗ (B ∗ C) = B ∗ (A ∗ C) := by
  rw [← sepConj_assoc, sepConj_comm A B, sepConj_assoc]

theorem bv64_norm_zero (x : BitVec 64) : x = x + BitVec.ofNat 64 0 :=
  (BitVec.add_zero x).symm

theorem bv64_norm_step (x : BitVec 64) (a b c : Nat) (h : (a + b) % 2 ^ 64 = c) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← h]
  exact congrArg (x + ·) (BitVec.eq_of_toNat_eq (by simp))

theorem bv64_norm_add_eq (a b r : BitVec 64) (k1 k2 kOut : Nat)
    (ha : a = r + BitVec.ofNat 64 k1) (hb : b = BitVec.ofNat 64 k2)
    (hsum : (k1 + k2) % 2 ^ 64 = kOut) : a + b = r + BitVec.ofNat 64 kOut := by
  rw [ha, hb]; exact bv64_norm_step r k1 k2 kOut hsum

theorem bv64_norm_sub_eq (a b r : BitVec 64) (k1 k2 kOut : Nat)
    (ha : a = r + BitVec.ofNat 64 k1) (hb : b = BitVec.ofNat 64 k2)
    (hdiff : (k1 + (2 ^ 64 - k2 % 2 ^ 64)) % 2 ^ 64 = kOut) :
    a - b = r + BitVec.ofNat 64 kOut := by
  rw [ha, hb, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hneg : -(BitVec.ofNat 64 k2) = BitVec.ofNat 64 (2 ^ 64 - k2 % 2 ^ 64) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hneg, ← BitVec.ofNat_add, ← hdiff]
  exact congrArg (r + ·) (BitVec.eq_of_toNat_eq (by simp))

theorem bv64_const_add_eq (a b : BitVec 64) (ka kb kOut : Nat)
    (ha : a = BitVec.ofNat 64 ka) (hb : b = BitVec.ofNat 64 kb)
    (hsum : (ka + kb) % 2 ^ 64 = kOut) : a + b = BitVec.ofNat 64 kOut := by
  rw [ha, hb, ← BitVec.ofNat_add, ← hsum]; exact BitVec.eq_of_toNat_eq (by simp)

theorem bv64_const_sub_eq (a b : BitVec 64) (ka kb kOut : Nat)
    (ha : a = BitVec.ofNat 64 ka) (hb : b = BitVec.ofNat 64 kb)
    (hdiff : (ka + (2 ^ 64 - kb % 2 ^ 64)) % 2 ^ 64 = kOut) :
    a - b = BitVec.ofNat 64 kOut := by
  rw [ha, hb, BitVec.sub_eq_add_neg]
  have hneg : -(BitVec.ofNat 64 kb) = BitVec.ofNat 64 (2 ^ 64 - kb % 2 ^ 64) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hneg, ← BitVec.ofNat_add, ← hdiff]; exact BitVec.eq_of_toNat_eq (by simp)

theorem bv64_eq_of_norm {a b r : BitVec 64} {k : Nat}
    (ha : a = r + BitVec.ofNat 64 k) (hb : b = r + BitVec.ofNat 64 k) : a = b :=
  ha.trans hb.symm

theorem list_length_cons_eq {α : Type _} (x : α) {xs : List α} {n k : Nat}
    (hx : xs.length = n) (hsum : n + 1 = k) : (x :: xs).length = k := by
  rw [List.length_cons, hx, hsum]

theorem list_length_append_eq {α : Type _} {xs ys : List α} {m n k : Nat}
    (hx : xs.length = m) (hy : ys.length = n) (hsum : m + n = k) :
    (xs ++ ys).length = k := by rw [List.length_append, hx, hy, hsum]

theorem list_length_take_eq {α : Type _} {xs : List α} {k m out : Nat}
    (hx : xs.length = m) (hmin : min k m = out) : (xs.take k).length = out := by
  rw [List.length_take, hx, hmin]

theorem list_length_drop_eq {α : Type _} {xs : List α} {k m out : Nat}
    (hx : xs.length = m) (hsub : m - k = out) : (xs.drop k).length = out := by
  rw [List.length_drop, hx, hsub]

theorem mdp_bupd_sepConj_mono {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj Q1 Q2)

theorem mdp_bupd_entails_eq_right {P Q1 Q2 : SepProp}
    (h : P ⊢ |==> Q1) (heq : Q1 = Q2) : P ⊢ |==> Q2 := heq ▸ h

theorem mdp_bupd_entails_of_eq_intro {P Q : SepProp} (heq : P = Q) : P ⊢ |==> Q :=
  Entails.trans (Entails.of_eq heq) (AtomSep.bupd_intro Q)

theorem reaches_uninit_split_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R flatP : SepProp} {base : BitVec 64} {total : Nat} {sizes : List Nat}
    {post : BitVec 64 → SepProp}
    (htotal : total = sizes.sum) (hbound : total ≤ 2 ^ 64)
    (hpull : P ⊢ ptsToUninit base total ∗ R)
    (hflat : VDec.IR.allocaSlotsUninit base sizes ∗ R = flatP)
    (hnext : Reaches onExit pc flatP post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull ?_) hnext
  rw [VDec.IR.ptsToUninit_split_slots base total sizes htotal hbound, hflat]
  exact Entails.rfl

theorem reaches_reclaim_slots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {base : BitVec 64} {total : Nat} {sizes : List Nat}
    {post : BitVec 64 → SepProp}
    (htotal : total = sizes.sum) (hbound : total ≤ 2 ^ 64)
    (hent : P ⊢ |==> (VDec.IR.allocaSlotsUninit base sizes ∗ R))
    (hnext : Reaches onExit pc (ptsToUninit base total ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.bupd_left (Entails.trans hent (AtomSep.bupd_mono ?_)) hnext
  exact sepConj_mono_left R (VDec.IR.ptsToUninit_reclaim_slots base total sizes htotal hbound)

theorem reaches_forget_u128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (v : BitVec 128) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU128 p .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 16 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo_len p 16 rfl (by dsimp only [ptsToU128] at hperm; exact hperm) hk

public meta section

open Lean Meta Elab Tactic

private def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private def sepPropTy : Expr := mkConst ``AtomSep.SepProp
private def mkSepConjE (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private def mkBv64Lit (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (n % (2 ^ 64)))
private def mkBv64AddLit (a : Expr) (n : Nat) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[a, mkBv64Lit n]
private def mkEqReflE (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty a
private def mkEqSymmE (ty a b h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) ty a b h
private def mkEqTransE (ty a b c h1 h2 : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c h1 h2
private def mkCongrE (ty1 ty2 a b f h : Expr) : Expr :=
  mkApp6 (mkConst ``congrArg [Level.one, Level.one]) ty1 ty2 a b f h

private partial def getNatLitE? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isConstOf ``Nat.zero then some 0
  else if e.isAppOfArity ``Nat.succ 1 then (getNatLitE? e.appArg!).map (· + 1)
  else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLitE? (e.getArg! 1)
  else
    let bin? (nm6 nm2 : Name) (f : Nat → Nat → Nat) :=
      if e.isAppOfArity nm6 6 then
        (getNatLitE? (e.getArg! 4)).bind fun a => (getNatLitE? (e.getArg! 5)).map (f a)
      else if e.isAppOfArity nm2 2 then
        (getNatLitE? (e.getArg! 0)).bind fun a => (getNatLitE? (e.getArg! 1)).map (f a)
      else none
    (bin? ``HAdd.hAdd ``Nat.add (· + ·)).orElse fun _ =>
    (bin? ``HSub.hSub ``Nat.sub (· - ·)).orElse fun _ =>
    bin? ``HMul.hMul ``Nat.mul (· * ·)

private partial def getBv64ConstProof? (e : Expr) : Option (Nat × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 then
    (getNatLitE? (e.getArg! 1)).map fun raw =>
      let k := raw % (2 ^ 64); (k, mkEqReflE bv64Ty (mkBv64Lit k))
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let (a, b) := (e.getArg! 4, e.getArg! 5)
    match getBv64ConstProof? a, getBv64ConstProof? b with
    | some (ka, ha), some (kb, hb) =>
      let kOut := (if isAdd then ka + kb else ka + (2 ^ 64 - kb % (2 ^ 64))) % (2 ^ 64)
      let c := if isAdd then ``bv64_const_add_eq else ``bv64_const_sub_eq
      some (kOut, mkAppN (mkConst c)
        #[a, b, mkNatLit ka, mkNatLit kb, mkNatLit kOut, ha, hb,
          mkEqReflE (mkConst ``Nat) (mkNatLit kOut)])
    | _, _ => none
  else none

private partial def normBv64Addr (e : Expr) (unfoldLet : Bool := true) :
    MetaM (Expr × Nat × Expr) := do
  let e := e.cleanupAnnotations
  let isAdd := e.isAppOfArity ``HAdd.hAdd 6
  let isSub := unfoldLet && e.isAppOfArity ``HSub.hSub 6
  if isAdd || isSub then
    let (lhs, rhs) := (e.getArg! 4, e.getArg! 5)
    if let some (k, hR) := getBv64ConstProof? rhs then
      let (root, k0, hL) ← normBv64Addr lhs unfoldLet
      let kOut := (if isAdd then k0 + k else k0 + (2 ^ 64 - k % (2 ^ 64))) % (2 ^ 64)
      let c := if isAdd then ``bv64_norm_add_eq else ``bv64_norm_sub_eq
      return (root, kOut, mkAppN (mkConst c)
        #[lhs, rhs, root, mkNatLit k0, mkNatLit k, mkNatLit kOut, hL, hR,
          mkEqReflE (mkConst ``Nat) (mkNatLit kOut)])
  if unfoldLet then
    if let some fid := e.fvarId? then
      if let some val := ((← getLCtx).find? fid).bind (·.value?) then
        return ← normBv64Addr val true
  return (e, 0, mkApp (mkConst ``bv64_norm_zero) e)

private def matchBv64Addr? (a b : Expr) : MetaM (Option Expr) := do
  let (a, b) := (a.cleanupAnnotations, b.cleanupAnnotations)
  if a == b || (← withReducible (isDefEq a b)) then return some (mkEqReflE bv64Ty a)
  let (rA, oA, hA) ← normBv64Addr a
  let (rB, oB, hB) ← normBv64Addr b
  if oA == oB && (rA == rB || (← withReducible (isDefEq rA rB))) then
    return some (mkAppN (mkConst ``bv64_eq_of_norm) #[a, b, rA, mkNatLit oA, hA, hB])
  return none

private partial def collectAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectAtoms (e.getArg! 1) (collectAtoms (e.getArg! 0) acc)
  else acc.push e

private def foldSepList : List Expr → Expr
  | [] => mkConst ``AtomSep.emp
  | [a] => a
  | a :: rest => mkSepConjE a (foldSepList rest)

private partial def pullSingleAtomEq? (P target : Expr) : Option (Option Expr × Expr) :=
  if P == target then some (none, mkEqReflE sepPropTy P)
  else
    let Pc := P.cleanupAnnotations
    if !Pc.isAppOfArity ``AtomSep.sepConj 2 then none
    else
      let (A, B) := (Pc.getArg! 0, Pc.getArg! 1)
      match pullSingleAtomEq? A target with
      | some (none, _) => some (some B, mkEqReflE sepPropTy P)
      | some (some RA, hA) =>
        let f := Expr.lam `x sepPropTy (mkSepConjE (.bvar 0) B) .default
        let h1 := mkCongrE sepPropTy sepPropTy A (mkSepConjE target RA) f hA
        let mid := mkSepConjE (mkSepConjE target RA) B
        let out := mkSepConjE target (mkSepConjE RA B)
        some (some (mkSepConjE RA B),
          mkEqTransE sepPropTy P mid out h1 (mkApp3 (mkConst ``AtomSep.sepConj_assoc) target RA B))
      | none =>
        match pullSingleAtomEq? B target with
        | some (none, _) => some (some A, mkApp2 (mkConst ``AtomSep.sepConj_comm) A target)
        | some (some RB, hB) =>
          let f := Expr.lam `x sepPropTy (mkSepConjE A (.bvar 0)) .default
          let h1 := mkCongrE sepPropTy sepPropTy B (mkSepConjE target RB) f hB
          let mid := mkSepConjE A (mkSepConjE target RB)
          let out := mkSepConjE target (mkSepConjE A RB)
          some (some (mkSepConjE A RB),
            mkEqTransE sepPropTy P mid out h1 (mkApp3 (mkConst ``mdp_sepConj_left_comm) A target RB))
        | none => none

private partial def replaceSingleAtomEq? (P target newTarget hTarget : Expr) :
    Option (Expr × Expr) :=
  if P == target then some (newTarget, hTarget)
  else
    let Pc := P.cleanupAnnotations
    if !Pc.isAppOfArity ``AtomSep.sepConj 2 then none
    else
      let (A, B) := (Pc.getArg! 0, Pc.getArg! 1)
      match replaceSingleAtomEq? A target newTarget hTarget with
      | some (A', hA) =>
        let f := Expr.lam `x sepPropTy (mkSepConjE (.bvar 0) B) .default
        some (mkSepConjE A' B, mkCongrE sepPropTy sepPropTy A A' f hA)
      | none =>
        (replaceSingleAtomEq? B target newTarget hTarget).map fun (B', hB) =>
          let f := Expr.lam `x sepPropTy (mkSepConjE A (.bvar 0)) .default
          (mkSepConjE A B', mkCongrE sepPropTy sepPropTy B B' f hB)

private partial def pullAtomListEqM (P : Expr) : List Expr → MetaM (Expr × Expr × Expr)
  | [] =>
    let emp := mkConst ``AtomSep.emp
    return (emp, P, mkEqSymmE sepPropTy (mkSepConjE emp P) P
      (mkApp (mkConst ``AtomSep.emp_sepConj) P))
  | [t] => do
    let some (frame?, hEq) := pullSingleAtomEq? P t
      | throwError "pullAtomListEqM: atom not found: {t}"
    match frame? with
    | some R => return (t, R, hEq)
    | none =>
      let emp := mkConst ``AtomSep.emp
      let hEmp := mkEqSymmE sepPropTy (mkSepConjE t emp) t (mkApp (mkConst ``AtomSep.sepConj_emp) t)
      return (t, emp, mkEqTransE sepPropTy P t (mkSepConjE t emp) hEq hEmp)
  | t :: rest => do
    let some (some R1, h1) := pullSingleAtomEq? P t
      | throwError "pullAtomListEqM: atom not found or no frame left for {t}"
    let (restE, R2, h2) ← pullAtomListEqM R1 rest
    let f := Expr.lam `x sepPropTy (mkSepConjE t (.bvar 0)) .default
    let hCong := mkCongrE sepPropTy sepPropTy R1 (mkSepConjE restE R2) f h2
    let mid := mkSepConjE t (mkSepConjE restE R2)
    let matched := mkSepConjE t restE
    let out := mkSepConjE matched R2
    let hAssoc := mkEqSymmE sepPropTy out mid (mkApp3 (mkConst ``AtomSep.sepConj_assoc) t restE R2)
    return (matched, R2, mkEqTransE sepPropTy P mid out
      (mkEqTransE sepPropTy P (mkSepConjE t R1) mid h1 hCong) hAssoc)

private partial def evalNatListM? (e : Expr) : MetaM (Option (List Nat)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    let some n := getNatLitE? (← whnf (e.getArg! 1)) | return none
    return (← evalNatListM? (e.getArg! 2)).map (n :: ·)
  return none

private def mkNatListE (ns : List Nat) : Expr :=
  ns.foldr (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit n) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))

private def mkNatLe2Pow64 (n : Nat) : Option Expr :=
  if n ≤ 2 ^ 64 then
    some (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit n)
      (mkNatLit (2 ^ 64)) (mkEqReflE (mkConst ``Bool) (mkConst ``Bool.true)))
  else none

private def mkSepConjCongr (a1 a2 b1 b2 ha hb : Expr) : Expr :=
  let h1 := mkCongrE sepPropTy sepPropTy a1 a2
    (Expr.lam `x sepPropTy (mkSepConjE (.bvar 0) b1) .default) ha
  let h2 := mkCongrE sepPropTy sepPropTy b1 b2
    (Expr.lam `x sepPropTy (mkSepConjE a2 (.bvar 0)) .default) hb
  mkEqTransE sepPropTy (mkSepConjE a1 b1) (mkSepConjE a2 b1) (mkSepConjE a2 b2) h1 h2

private partial def flattenNormSlots (baseExpr root : Expr) (baseOff : Nat)
    (sizes : List Nat) (frameR : Expr) : MetaM (Expr × Expr) := do
  let rec go (idx off : Nat) : List Nat → MetaM (Expr × Expr)
    | [] => return (frameR, mkApp (mkConst ``AtomSep.emp_sepConj) frameR)
    | sz :: tail => do
      let totOff := (baseOff + off) % (2 ^ 64)
      let niceAddr ← if totOff == 0 then pure root else mkBv64AddLit root totOff
      let rawAddr ← if idx == 0 then pure baseExpr
        else mkAppM ``HAdd.hAdd #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
      let some hAddr ← matchBv64Addr? rawAddr niceAddr
        | throwError "sym_uninit_split: internal address norm failed"
      let f := Expr.lam `x bv64Ty (mkApp2 (mkConst ``AtomSep.ptsToUninit) (.bvar 0) (mkNatLit sz)) .default
      let hSlot := mkCongrE bv64Ty sepPropTy rawAddr niceAddr f hAddr
      let rawAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) rawAddr (mkNatLit sz)
      let niceAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) niceAddr (mkNatLit sz)
      match tail with
      | [] =>
        return (mkSepConjE niceAtom frameR,
          mkSepConjCongr rawAtom niceAtom frameR frameR hSlot (mkEqReflE sepPropTy frameR))
      | s2 :: rest =>
        let (flatRest, hRest) ← go (idx + 1) (off + sz) (s2 :: rest)
        let rawRest := mkApp3 (mkConst ``VDec.IR.allocaSlotsUninitAux) baseExpr
          (mkNatLit (off + sz)) (mkNatListE (s2 :: rest))
        let lhs := mkSepConjE (mkSepConjE rawAtom rawRest) frameR
        let mid := mkSepConjE rawAtom (mkSepConjE rawRest frameR)
        let out := mkSepConjE niceAtom flatRest
        let hAssoc := mkApp3 (mkConst ``AtomSep.sepConj_assoc) rawAtom rawRest frameR
        let hStep := mkSepConjCongr rawAtom niceAtom (mkSepConjE rawRest frameR) flatRest hSlot hRest
        return (out, mkEqTransE sepPropTy lhs mid out hAssoc hStep)
  go 0 0 sizes

def symUninitSplitCore (baseStx sizesStx : Syntax) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !tgt.isAppOfArity ``AtomSep.Reaches 4 then
    throwError "sym_uninit_split: goal is not an `AtomSep.Reaches` judgment"
  let (onExit, pc, P, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
  let baseExpr ← elabTerm baseStx (some bv64Ty)
  let sizesRaw ← elabTerm sizesStx (some (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)))
  let some sizes ← evalNatListM? sizesRaw
    | throwError "sym_uninit_split: expected concrete `List Nat`, got {sizesRaw}"
  let wantTotal := sizes.sum
  let mut found : Option (Expr × Expr × Expr × Expr) := none
  for a in collectAtoms P do
    let ac := a.cleanupAnnotations
    if ac.isAppOfArity ``AtomSep.ptsToUninit 2 && getNatLitE? (ac.getArg! 1) == some wantTotal then
      if let some hAddr ← matchBv64Addr? (ac.getArg! 0) baseExpr then
        found := some (a, ac.getArg! 0, ac.getArg! 1, hAddr); break
  let some (atom, cellBase, totalExpr, hAddr) := found
    | throwError "sym_uninit_split: no `ptsToUninit _ {wantTotal}` matching {baseExpr}"
  let (matched, frameR, hPullEq) ← pullAtomListEqM P [atom]
  let hPull0 := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConjE matched frameR) hPullEq
  let hPull :=
    if cellBase == baseExpr then hPull0
    else
      let f := Expr.lam `x bv64Ty (mkApp2 (mkConst ``AtomSep.ptsToUninit) (.bvar 0) totalExpr) .default
      let targetAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) baseExpr totalExpr
      let hStep := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) matched targetAtom frameR
        (mkApp3 (mkConst ``AtomSep.Entails.of_eq) matched targetAtom
          (mkCongrE bv64Ty sepPropTy cellBase baseExpr f hAddr))
      mkApp5 (mkConst ``AtomSep.Entails.trans)
        P (mkSepConjE matched frameR) (mkSepConjE targetAtom frameR) hPull0 hStep
  let some hBound := mkNatLe2Pow64 wantTotal
    | throwError "sym_uninit_split: total {wantTotal} exceeds 2^64"
  let (root, baseOff, _) ← normBv64Addr baseExpr false
  let (flatP, hFlat) ← flattenNormSlots baseExpr root baseOff sizes frameR
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar
    (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc flatP post)
  mvarId.assign (mkAppN (mkConst ``reaches_uninit_split_slots)
    #[onExit, pc, P, frameR, flatP, baseExpr, totalExpr, mkNatListE sizes, post,
      mkEqReflE (mkConst ``Nat) (mkNatLit wantTotal), hBound, hPull, hFlat, nextMVar])
  replaceMainGoal [nextMVar.mvarId!]

syntax (name := symUninitSplitTac) "sym_uninit_split" ppSpace colGt term "," ppSpace term : tactic
@[tactic symUninitSplitTac] def evalSymUninitSplit : Tactic := fun stx =>
  withMainContext (symUninitSplitCore stx[1] stx[3])

private def isFullDfracM (dq : Expr) : MetaM Bool := do
  let dq := dq.cleanupAnnotations
  if dq.isConstOf ``AtomSep.Dfrac.full then return true
  withReducible (isDefEq dq (mkConst ``AtomSep.Dfrac.full))

private partial def getListLitLen? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then (getListLitLen? (e.getArg! 2)).map (· + 1)
  else none

private partial def evalNatM? (e : Expr) (fuel : Nat := 128) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  if let some n := getNatLitE? e then return some n
  let e ← whnf e
  if let some n := getNatLitE? e then return some n
  if e.isAppOfArity ``Nat.succ 1 then
    return (← evalNatM? e.appArg! (fuel - 1)).map (· + 1)
  if e.isAppOfArity ``Nat.add 2 || e.isAppOfArity ``HAdd.hAdd 6 then
    let (a, b) := if e.isAppOfArity ``Nat.add 2 then (e.getArg! 0, e.getArg! 1)
      else (e.getArg! 4, e.getArg! 5)
    match ← evalNatM? a (fuel - 1), ← evalNatM? b (fuel - 1) with
    | some x, some y => return some (x + y) | _, _ => return none
  if e.isAppOfArity ``Nat.sub 2 || e.isAppOfArity ``HSub.hSub 6 then
    let (a, b) := if e.isAppOfArity ``Nat.sub 2 then (e.getArg! 0, e.getArg! 1)
      else (e.getArg! 4, e.getArg! 5)
    match ← evalNatM? a (fuel - 1), ← evalNatM? b (fuel - 1) with
    | some x, some y => return some (x - y) | _, _ => return none
  if e.isAppOfArity ``List.length 2 then
    let xs ← whnf (e.getArg! 1)
    if xs.isAppOfArity ``List.nil 1 then return some 0
    if xs.isAppOfArity ``List.cons 3 then
      return (← evalNatM? (← mkAppM ``List.length #[xs.getArg! 2]) (fuel - 1)).map (· + 1)
  return none

private partial def inferByteListLen? (bs : Expr) : MetaM (Option (Nat × Expr)) := do
  let bs := bs.cleanupAnnotations
  let natTy := mkConst ``Nat
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  if let some n := getListLitLen? bs then return some (n, mkEqReflE natTy (mkNatLit n))
  for (fn, sz, lem) in #[
      (``Arm64.leBytes128, 16, ``AtomSep.Pure.leBytes128_length),
      (``Arm64.leBytes64, 8, ``AtomSep.Pure.leBytes64_length),
      (``Arm64.leBytes32, 4, ``AtomSep.Pure.leBytes32_length),
      (``Arm64.leBytes16, 2, ``AtomSep.Pure.leBytes16_length)] do
    if bs.isAppOfArity fn 1 then return some (sz, mkApp (mkConst lem) (bs.getArg! 0))
  if bs.isAppOfArity ``List.cons 3 then
    if let some (n, hn) ← inferByteListLen? (bs.getArg! 2) then
      let tot := n + 1
      return some (tot, mkAppN (mkConst ``list_length_cons_eq [Level.zero])
        #[bv8, bs.getArg! 1, bs.getArg! 2, mkNatLit n, mkNatLit tot, hn, mkEqReflE natTy (mkNatLit tot)])
  if bs.isAppOfArity ``HAppend.hAppend 6 || bs.isAppOfArity ``List.append 3 then
    let (a, b) := if bs.isAppOfArity ``HAppend.hAppend 6
      then (bs.getArg! 4, bs.getArg! 5) else (bs.getArg! 1, bs.getArg! 2)
    if let some (na, ha) ← inferByteListLen? a then
      if let some (nb, hb) ← inferByteListLen? b then
        let tot := na + nb
        return some (tot, mkAppN (mkConst ``list_length_append_eq [Level.zero])
          #[bv8, a, b, mkNatLit na, mkNatLit nb, mkNatLit tot, ha, hb, mkEqReflE natTy (mkNatLit tot)])
  if bs.isAppOfArity ``List.take 3 || bs.isAppOfArity ``List.drop 3 then
    let isTake := bs.isAppOfArity ``List.take 3
    let kExpr := bs.getArg! 1
    if let some k ← evalNatM? kExpr then
      if let some (m, hm) ← inferByteListLen? (bs.getArg! 2) then
        let out := if isTake then min k m else m - k
        let lem := if isTake then ``list_length_take_eq else ``list_length_drop_eq
        return some (out, mkAppN (mkConst lem [Level.zero])
          #[bv8, bs.getArg! 2, kExpr, mkNatLit m, mkNatLit out, hm, mkEqReflE natTy (mkNatLit out)])
  let lenExpr ← mkAppM ``List.length #[bs]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty := decl.type.cleanupAnnotations
    if ty.isAppOfArity ``Eq 3 then
      let (lhs, rhs) := (ty.getArg! 1, ty.getArg! 2)
      if let some n := getNatLitE? rhs then
        if ← withReducible (isDefEq lhs lenExpr) then return some (n, decl.toExpr)
      if let some n := getNatLitE? lhs then
        if ← withReducible (isDefEq rhs lenExpr) then return some (n, mkEqSymmE natTy lhs rhs decl.toExpr)
  if bs.isAppOfArity ``Subtype.val 3 then
    try
      let propPrf ← mkAppM ``Subtype.property #[bs.getArg! 2]
      let propTy ← whnf (← inferType propPrf)
      if propTy.isAppOfArity ``Eq 3 then
        if let some n := getNatLitE? (propTy.getArg! 2) then
          if ← withReducible (isDefEq (propTy.getArg! 1) lenExpr) then return some (n, propPrf)
    catch _ => pure ()
  if bs.isAppOfArity ``Array.toList 2 then
    let arr := (bs.getArg! 1).cleanupAnnotations
    if arr.isAppOfArity ``Vector.toArray 3 then
      if let some n := getNatLitE? (arr.getArg! 1) then
        let prf := mkEqTransE natTy lenExpr (← mkAppM ``Array.size #[arr]) (mkNatLit n)
          (← mkAppM ``Array.length_toList #[arr]) (← mkAppM ``Vector.size_toArray #[arr.getArg! 2])
        if ← isDefEq (← inferType prf) (← mkEq lenExpr (mkNatLit n)) then return some (n, prf)
  if bs.isAppOfArity ``List.Vector.toList 3 || bs.isAppOfArity ``Vector.toList 3 then
    if let some n := getNatLitE? (bs.getArg! 1) then
      let lem := if bs.isAppOfArity ``List.Vector.toList 3 then ``Subtype.property else ``Vector.length_toList
      try return some (n, ← mkAppM lem #[bs.getArg! 2]) catch _ => pure ()
  try
    if let some n ← evalNatM? lenExpr then return some (n, mkEqReflE natTy (mkNatLit n))
  catch _ => pure ()
  return none

private def classifyReclaimAtom? (a : Expr) :
    MetaM (Option (Expr × Nat × (Expr → Expr → Expr))) := do
  let ac := a.cleanupAnnotations
  let mkRew (cellAddr : Expr) (sz : Nat) (hBase : Expr) (slotAddr hAddr : Expr) : Expr :=
    if cellAddr == slotAddr then hBase
    else
      let f := Expr.lam `x bv64Ty (mkApp2 (mkConst ``AtomSep.ptsToUninit) (.bvar 0) (mkNatLit sz)) .default
      mkApp5 (mkConst ``mdp_bupd_entails_eq_right) a
        (mkApp2 (mkConst ``AtomSep.ptsToUninit) cellAddr (mkNatLit sz))
        (mkApp2 (mkConst ``AtomSep.ptsToUninit) slotAddr (mkNatLit sz))
        hBase (mkCongrE bv64Ty sepPropTy cellAddr slotAddr f hAddr)
  if ac.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if let some sz := getNatLitE? (ac.getArg! 1) then
      let cellAddr := ac.getArg! 0
      return some (cellAddr, sz, fun slotAddr hAddr =>
        if cellAddr == slotAddr then mkApp (mkConst ``AtomSep.bupd_intro) a
        else
          let f := Expr.lam `x bv64Ty (mkApp2 (mkConst ``AtomSep.ptsToUninit) (.bvar 0) (mkNatLit sz)) .default
          mkApp3 (mkConst ``mdp_bupd_entails_of_eq_intro) a
            (mkApp2 (mkConst ``AtomSep.ptsToUninit) slotAddr (mkNatLit sz))
            (mkCongrE bv64Ty sepPropTy cellAddr slotAddr f hAddr))
  for (fn, sz, lem) in #[
      (``AtomSep.ptsToU128, 16, ``VDec.IR.ptsToU128_to_uninit),
      (``AtomSep.ptsToU64, 8, ``VDec.IR.ptsToU64_to_uninit),
      (``AtomSep.ptsToU32, 4, ``VDec.IR.ptsToU32_to_uninit),
      (``AtomSep.ptsToU16, 2, ``VDec.IR.ptsToU16_to_uninit),
      (``AtomSep.ptsToU8, 1, ``VDec.IR.ptsToU8_to_uninit)] do
    if ac.isAppOfArity fn 3 then
      if ← isFullDfracM (ac.getArg! 1) then
        let cellAddr := ac.getArg! 0
        return some (cellAddr, sz, mkRew cellAddr sz (mkApp2 (mkConst lem) cellAddr (ac.getArg! 2)))
  if ac.isAppOfArity ``AtomSep.ptsTo 3 then
    if ← isFullDfracM (ac.getArg! 1) then
      let (cellAddr, bs) := (ac.getArg! 0, ac.getArg! 2)
      if let some (sz, hLen) ← inferByteListLen? bs then
        return some (cellAddr, sz, mkRew cellAddr sz
          (mkApp4 (mkConst ``VDec.IR.ptsTo_to_uninit_len) cellAddr bs (mkNatLit sz) hLen))
  return none

private def combineReclaimBupds : List (Expr × Expr × Expr) → Expr
  | [] => mkApp (mkConst ``AtomSep.bupd_intro) (mkConst ``AtomSep.emp)
  | [(_, _, h)] => h
  | (a, t, h) :: rest =>
    mkApp6 (mkConst ``mdp_bupd_sepConj_mono) a (foldSepList (rest.map (·.1)))
      t (foldSepList (rest.map (·.2.1))) h (combineReclaimBupds rest)

private def extractReclaimAddr? (a : Expr) : MetaM (Option Expr) := do
  let ac := a.cleanupAnnotations
  if ac.isAppOfArity ``AtomSep.ptsToUninit 2 then return some (ac.getArg! 0)
  if ac.isAppOfArity ``AtomSep.ptsToU128 3 || ac.isAppOfArity ``AtomSep.ptsToU64 3 ||
     ac.isAppOfArity ``AtomSep.ptsToU32 3 || ac.isAppOfArity ``AtomSep.ptsToU16 3 ||
     ac.isAppOfArity ``AtomSep.ptsToU8 3 || ac.isAppOfArity ``AtomSep.ptsTo 3 then
    if ← isFullDfracM (ac.getArg! 1) then return some (ac.getArg! 0)
  return none

def symReclaimCore (baseStx : Syntax) (totalStx? : Option Syntax) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !tgt.isAppOfArity ``AtomSep.Reaches 4 then
    throwError "sym_reclaim: goal is not an `AtomSep.Reaches` judgment"
  let (onExit, pc, P, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
  let baseExpr ← elabTerm baseStx (some bv64Ty)
  let totalLimit? : Option Nat ← match totalStx? with
    | none => pure none
    | some tStx =>
      let te ← elabTerm tStx (some (mkConst ``Nat))
      let some n := getNatLitE? (← whnf te)
        | throwError "sym_reclaim: expected concrete `Nat` total size, got {te}"
      pure (some n)
  let (baseRoot, baseOff, _) ← normBv64Addr baseExpr
  let mod64 : Nat := 2 ^ 64
  let negBaseOff : Nat := (mod64 - baseOff % mod64) % mod64
  let atoms := collectAtoms P
  let mut cands : Array (Nat × Expr × Expr × Nat × Expr × Nat × (Expr → Expr → Expr)) := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!
    let some rawAddr ← extractReclaimAddr? a | continue
    let (cellRoot, cellOff, hCellNorm) ← normBv64Addr rawAddr
    if !(cellRoot == baseRoot || (← withReducible (isDefEq cellRoot baseRoot))) then continue
    if let some lim := totalLimit? then
      if (cellOff + negBaseOff) % mod64 >= lim then continue
    if let some (cellAddr, sz, mkBupd) ← classifyReclaimAtom? a then
      if sz > 0 then cands := cands.push (i, cellAddr, cellRoot, cellOff, hCellNorm, sz, mkBupd)
  let mut used := Array.replicate cands.size false
  let mut matchedTriples : List (Expr × Expr × Expr) := []
  let mut sizes : List Nat := []
  let mut off : Nat := 0
  let mut idx : Nat := 0
  while true do
    if let some lim := totalLimit? then if off >= lim then break
    let targetOff := (baseOff + off) % mod64
    let mut found : Option (Nat × Nat × Expr × Expr × Expr × Expr × (Expr → Expr → Expr)) := none
    for j in [0 : cands.size] do
      if used[j]! then continue
      let (origI, cellAddr, cellRoot, cellOff, hCellNorm, sz, mkBupd) := cands[j]!
      if cellOff == targetOff && totalLimit?.all (fun lim => decide (off + sz ≤ lim)) then
        found := some (j, sz, atoms[origI]!, cellAddr, cellRoot, hCellNorm, mkBupd); break
    let some (j, sz, atom, cellAddr, cellRoot, hCellNorm, mkBupd) := found | break
    let slotAddr ← if idx == 0 then pure baseExpr
      else mkAppM ``HAdd.hAdd #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    let hAddr ←
      if cellAddr == slotAddr then pure (mkEqReflE bv64Ty cellAddr)
      else
        let (_, _, hSlotNorm) ← normBv64Addr slotAddr
        pure (mkAppN (mkConst ``bv64_eq_of_norm)
          #[cellAddr, slotAddr, cellRoot, mkNatLit targetOff, hCellNorm, hSlotNorm])
    used := used.set! j true
    sizes := sizes ++ [sz]
    matchedTriples := matchedTriples ++ [(atom, mkApp2 (mkConst ``AtomSep.ptsToUninit) slotAddr (mkNatLit sz), mkBupd slotAddr hAddr)]
    off := off + sz; idx := idx + 1
  if sizes.isEmpty then
    throwError "sym_reclaim: no contiguous exclusive/uninit slots found starting at {baseExpr}"
  let totalNat := sizes.sum
  if let some lim := totalLimit? then
    if totalNat != lim then
      throwError "sym_reclaim: reclaimed {totalNat} bytes at {baseExpr}, expected {lim}"
  let (sizesExpr, totalExpr) := (mkNatListE sizes, mkNatLit totalNat)
  let some hBound := mkNatLe2Pow64 totalNat | throwError "sym_reclaim: total {totalNat} exceeds 2^64"
  let (matchedExpr, frameR, hPullEq) ← pullAtomListEqM P (matchedTriples.map (·.1))
  let slotsPacked := mkApp2 (mkConst ``VDec.IR.allocaSlotsUninit) baseExpr sizesExpr
  let hEnt := mkApp5 (mkConst ``AtomSep.Entails.trans)
    P (mkSepConjE matchedExpr frameR)
    (mkApp (mkConst ``AtomSep.bupd) (mkSepConjE slotsPacked frameR))
    (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConjE matchedExpr frameR) hPullEq)
    (mkApp6 (mkConst ``mdp_bupd_sepConj_mono) matchedExpr frameR slotsPacked frameR
      (combineReclaimBupds matchedTriples) (mkApp (mkConst ``AtomSep.bupd_intro) frameR))
  let outP := mkSepConjE (mkApp2 (mkConst ``AtomSep.ptsToUninit) baseExpr totalExpr) frameR
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar
    (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc outP post)
  mvarId.assign (mkAppN (mkConst ``reaches_reclaim_slots)
    #[onExit, pc, P, frameR, baseExpr, totalExpr, sizesExpr, post,
      mkEqReflE (mkConst ``Nat) totalExpr, hBound, hEnt, nextMVar])
  replaceMainGoal [nextMVar.mvarId!]

syntax (name := symReclaim1Tac) "sym_reclaim" ppSpace colGt term : tactic
syntax (name := symReclaim2Tac) "sym_reclaim" ppSpace colGt term "," ppSpace term : tactic
@[tactic symReclaim1Tac] def evalSymReclaim1 : Tactic := fun stx =>
  withMainContext (symReclaimCore stx[1] none)
@[tactic symReclaim2Tac] def evalSymReclaim2 : Tactic := fun stx =>
  withMainContext (symReclaimCore stx[1] (some stx[3]))

private def gprFields : Array (Name × Option Name) := #[
  (``AtomSep.MachineRegs.x0, none), (``AtomSep.MachineRegs.x1, none),
  (``AtomSep.MachineRegs.x2, none), (``AtomSep.MachineRegs.x3, none),
  (``AtomSep.MachineRegs.x4, none), (``AtomSep.MachineRegs.x5, none),
  (``AtomSep.MachineRegs.x6, none), (``AtomSep.MachineRegs.x7, none),
  (``AtomSep.MachineRegs.x8, none), (``AtomSep.MachineRegs.x9, none),
  (``AtomSep.MachineRegs.x10, none), (``AtomSep.MachineRegs.x11, none),
  (``AtomSep.MachineRegs.x12, none), (``AtomSep.MachineRegs.x13, none),
  (``AtomSep.MachineRegs.x14, none), (``AtomSep.MachineRegs.x15, none),
  (``AtomSep.MachineRegs.x16, none), (``AtomSep.MachineRegs.x17, none),
  (``AtomSep.MachineRegs.x18, none),
  (``AtomSep.MachineRegs.x19, some ``AtomSep.CalleeSavedPreserved.x19_eq),
  (``AtomSep.MachineRegs.x20, some ``AtomSep.CalleeSavedPreserved.x20_eq),
  (``AtomSep.MachineRegs.x21, some ``AtomSep.CalleeSavedPreserved.x21_eq),
  (``AtomSep.MachineRegs.x22, some ``AtomSep.CalleeSavedPreserved.x22_eq),
  (``AtomSep.MachineRegs.x23, some ``AtomSep.CalleeSavedPreserved.x23_eq),
  (``AtomSep.MachineRegs.x24, some ``AtomSep.CalleeSavedPreserved.x24_eq),
  (``AtomSep.MachineRegs.x25, some ``AtomSep.CalleeSavedPreserved.x25_eq),
  (``AtomSep.MachineRegs.x26, some ``AtomSep.CalleeSavedPreserved.x26_eq),
  (``AtomSep.MachineRegs.x27, some ``AtomSep.CalleeSavedPreserved.x27_eq),
  (``AtomSep.MachineRegs.x28, some ``AtomSep.CalleeSavedPreserved.x28_eq),
  (``AtomSep.MachineRegs.x29, some ``AtomSep.CalleeSavedPreserved.x29_eq),
  (``AtomSep.MachineRegs.x30, none),
  (``AtomSep.MachineRegs.sp, some ``AtomSep.CalleeSavedPreserved.sp_eq)]

private def matchRegProj? (e : Expr) : Option (Nat × Expr) :=
  let ec := e.cleanupAnnotations
  match ec with
  | .proj ``AtomSep.MachineRegs idx arg =>
    if idx < gprFields.size then some (idx, arg.cleanupAnnotations) else none
  | _ =>
    (Array.range gprFields.size).findSome? fun idx =>
      if ec.isAppOfArity gprFields[idx]!.1 1 then some (idx, (ec.getArg! 0).cleanupAnnotations)
      else none

private partial def resolveRegField (reg : Expr) (fldIdx : Nat)
    (extraEqs : Array (Expr × Expr)) (lctxRev : Array LocalDecl) (fuel : Nat := 12) :
    MetaM (Expr × Expr) := do
  let reg := (← instantiateMVars reg).cleanupAnnotations
  let (fldName, csEq?) := gprFields[fldIdx]!
  let projE := mkApp (mkConst fldName) reg
  if fuel == 0 then return (projE, mkEqReflE bv64Ty projE)
  if reg.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    let v := (← instantiateMVars (reg.getArg! fldIdx)).cleanupAnnotations
    if let some (idx', reg') := matchRegProj? v then
      return ← resolveRegField reg' idx' extraEqs lctxRev (fuel - 1)
    return (v, mkEqReflE bv64Ty v)
  if let some fid := reg.fvarId? then
    if let some val := ((← getLCtx).find? fid).bind (·.value?) then
      return ← resolveRegField (← instantiateMVars val) fldIdx extraEqs lctxRev (fuel - 1)
  let checkEq (ty prf : Expr) : MetaM (Option (Expr × Expr)) := do
    let ty := (← instantiateMVars ty).cleanupAnnotations
    if !ty.isAppOfArity ``Eq 3 then return none
    let lhs := (ty.getArg! 1).cleanupAnnotations
    let rhs := (ty.getArg! 2).cleanupAnnotations
    let some (lIdx, lReg) := matchRegProj? lhs | return none
    if lIdx == fldIdx && lReg == reg && rhs != projE then
      if let some (idx', reg') := matchRegProj? rhs then
        let (v2, h2) ← resolveRegField reg' idx' extraEqs lctxRev (fuel - 1)
        if v2 == rhs then return some (rhs, prf)
        return some (v2, mkEqTransE bv64Ty projE rhs v2 prf h2)
      return some (rhs, prf)
    return none
  for (ty, prf) in extraEqs do
    if let some r ← checkEq ty prf then return r
  for decl in lctxRev do
    if let some r ← checkEq decl.type decl.toExpr then return r
  if let some csEqName := csEq? then
    let checkCs (ty prf : Expr) : MetaM (Option (Expr × Expr)) := do
      let ty := (← instantiateMVars ty).cleanupAnnotations
      if ty.isAppOfArity ``AtomSep.CalleeSavedPreserved 2 &&
         (ty.getArg! 1).cleanupAnnotations == reg then
        let rPrev := (ty.getArg! 0).cleanupAnnotations
        let hStep ← mkAppM csEqName #[prf]
        let (v2, h2) ← resolveRegField rPrev fldIdx extraEqs lctxRev (fuel - 1)
        let prevProj := mkApp (mkConst fldName) rPrev
        if v2 == prevProj then return some (prevProj, hStep)
        return some (v2, mkEqTransE bv64Ty projE prevProj v2 hStep h2)
      return none
    for (ty, prf) in extraEqs do
      if let some r ← checkCs ty prf then return r
    for decl in lctxRev do
      if let some r ← checkCs decl.type decl.toExpr then return r
  return (projE, mkEqReflE bv64Ty projE)

private def reducePcLetProj (pc : Expr) : MetaM Expr := do
  let pcC := pc.cleanupAnnotations
  if pcC.isAppOfArity ``AtomSep.MachineRegs.x30 1 then
    let arg := (pcC.getArg! 0).cleanupAnnotations
    if let some fid := arg.fvarId? then
      if let some val := ((← getLCtx).find? fid).bind (·.value?) then
        let vc := val.cleanupAnnotations
        if vc.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
          return (vc.getArg! 30).cleanupAnnotations
  return pc

/-- Normalize `regsOwn r` in an `AtomSep.Reaches` goal using local register
    equalities and `CalleeSavedPreserved` chains, plus optional extra proofs. -/
def symRegsCore (extraStx : Array Syntax) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !tgt.isAppOfArity ``AtomSep.Reaches 4 then
    throwError "sym_regs: goal is not an `AtomSep.Reaches` judgment"
  let (onExit, pc0, P, post) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
  let pc ← reducePcLetProj pc0
  let mut regsAtom? : Option (Expr × Expr) := none
  for a in collectAtoms P do
    let ac := a.cleanupAnnotations
    if ac.isAppOfArity ``AtomSep.regsOwn 1 then
      regsAtom? := some (a, (ac.getArg! 0).cleanupAnnotations); break
  let some (regsAtom, r) := regsAtom? | throwError "sym_regs: no `regsOwn _` atom found"
  let mut extraEqs : Array (Expr × Expr) := #[]
  for stx in extraStx do
    let prf ← elabTerm stx none
    extraEqs := extraEqs.push (← inferType prf, prf)
  let lctxRev := (← getLCtx).foldr (init := #[]) fun d acc =>
    if d.isImplementationDetail then acc else acc.push d
  let mut vals : Array Expr := #[]
  let mut prfs : Array Expr := #[]
  let mut changed := false
  for idx in [0 : gprFields.size] do
    let (v, h) ← resolveRegField r idx extraEqs lctxRev
    let orig := mkApp (mkConst gprFields[idx]!.1) r
    if v != orig then changed := true
    vals := vals.push v; prfs := prfs.push h
  if !changed && pc == pc0 then
    throwError "sym_regs: no register equalities found for {r}"
  let pstateE := mkApp (mkConst ``AtomSep.MachineRegs.pstate) r
  let fpsrE := mkApp (mkConst ``AtomSep.MachineRegs.fpsr) r
  let simdE := mkApp (mkConst ``AtomSep.MachineRegs.simd) r
  let r' := mkAppN (mkConst ``AtomSep.MachineRegs.mk) (vals ++ #[pstateE, fpsrE, simdE])
  let hRegs := mkAppN
    (mkConst ``LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.regs_eq_of_fields)
    (#[r, r'] ++ prfs ++
      #[mkEqReflE (← inferType pstateE) pstateE,
        mkEqReflE (← inferType fpsrE) fpsrE,
        mkEqReflE (← inferType simdE) simdE])
  let newAtom := mkApp (mkConst ``AtomSep.regsOwn) r'
  let some (P', hP) := replaceSingleAtomEq? P regsAtom newAtom hRegs
    | throwError "sym_regs: failed to replace `regsOwn` atom"
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar
    (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc P' post)
  mvarId.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre)
    #[onExit, pc, P, P', post, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P P' hP, nextMVar])
  replaceMainGoal [nextMVar.mvarId!]

syntax (name := symRegsTac) "sym_regs" (ppSpace "[" term,* "]")? : tactic
@[tactic symRegsTac] def evalSymRegs : Tactic := fun stx => withMainContext do
  let extras := if stx[1].isNone then #[] else stx[1][1].getSepArgs
  symRegsCore extras

end -- meta section

/-! ## 2. Shared `leBytes` / `word*` / `ptsTo` Byte & Split Helpers -/

theorem leBytes128_word128_pair64 (x y : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 x ++ leBytes64 y) 0) =
      leBytes64 x ++ leBytes64 y := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
    List.take_of_length_le (by simp)]

theorem readSlice32_leBytes64_quad (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 32 =
      leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d) := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

theorem word128_quad64_0 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  have h : leBytes128 (word128OfBytesLE
      (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 0) =
      leBytes64 a ++ leBytes64 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

theorem word128_quad64_16 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  have h : leBytes128 (word128OfBytesLE
      (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) 16) =
      leBytes64 c ++ leBytes64 d := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp),
      List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 c ++ leBytes64 d)).take 16 = leBytes64 c ++ leBytes64 d
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_word128_pair64] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

theorem word128_quad64_0_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  simpa only [List.append_assoc] using word128_quad64_0 a b c d

theorem word128_quad64_16_r (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  simpa only [List.append_assoc] using word128_quad64_16 a b c d

theorem truncate64_append64 (b a : BitVec 64) : (b ++ a).truncate 64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi]

theorem leBytes128_append64 (b a : BitVec 64) :
    leBytes128 (b ++ a) = leBytes64 a ++ leBytes64 b := by
  rw [← (by simp : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a),
    leBytes128_word128_pair64]

theorem word128_pair64_trunc64 (a b : BitVec 64) :
    (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0).truncate 64 = a := by
  rw [show word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a by simp]
  exact truncate64_append64 b a

theorem readSlice_zero_pair64 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 =
      leBytes64 a ++ leBytes64 b := rfl

theorem word64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

theorem word64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

theorem word128_pair_16 (x y : BitVec 128) :
    word128OfBytesLE (leBytes128 x ++ leBytes128 y) 16 = y := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 x ++ leBytes128 y) 16) =
      leBytes128 y := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_append,
      List.drop_eq_nil_of_le (by simp), List.nil_append,
      show 16 - (leBytes128 x).length = 0 by simp, List.drop_zero,
      List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) h

theorem mdp_ptsTo_pair64_split (p x y : BitVec 64) :
    ptsTo p .full (leBytes64 x ++ leBytes64 y) =
      (ptsToU64 p .full x ∗ ptsToU64 (p + 8#64) .full y) :=
  (ptsToU64_pair_eq p x y).symm

theorem ptsTo_quad64_split (p a b c d : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗
       ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d) := by
  rw [ptsTo_append (addr := p) (by simp),
    show (leBytes64 a ++ leBytes64 b).length = 16 from rfl,
    show p + BitVec.ofNat 64 16 = p + 16#64 from rfl,
    mdp_ptsTo_pair64_split p a b, mdp_ptsTo_pair64_split (p + 16#64) c d,
    show (p + 16#64) + 8#64 = p + 24#64 by bv_omega]
  simp only [sepConj_assoc]

private theorem pair32_low_byte (a b : BitVec 32) (s : Nat) (hs : s + 8 ≤ 32) :
    BitVec.extractLsb' s 8 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      BitVec.extractLsb' s 8 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show s + i < 32 by omega, show s + i < 64 by omega]

private theorem pair32_high_byte (a b : BitVec 32) (s : Nat) (hs : s + 8 ≤ 32) :
    BitVec.extractLsb' (32 + s) 8 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      BitVec.extractLsb' s 8 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha : a.getLsbD (32 + s + i) = false := by
    rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
  simp [hi, show s + i < 32 by omega, show ¬ (32 + s + i < 32) by omega,
    show 32 + s + i < 64 by omega, show 32 + s + i - 32 = s + i by omega, ha]

theorem ptsTo_pair32_eq_u64 (p : BitVec 64) (a b : BitVec 32) :
    ptsToU64 p .full (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
  have hbytes : leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
      leBytes32 a ++ leBytes32 b := by
    simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    exact ⟨pair32_low_byte a b 0 (by decide), pair32_low_byte a b 8 (by decide),
      pair32_low_byte a b 16 (by decide), pair32_low_byte a b 24 (by decide),
      pair32_high_byte a b 0 (by decide), pair32_high_byte a b 8 (by decide),
      pair32_high_byte a b 16 (by decide), pair32_high_byte a b 24 (by decide)⟩
  dsimp only [ptsToU64, ptsToU32]
  rw [hbytes, ptsTo_append (addr := p) (by simp)]; simp only [AtomSep.Pure.leBytes32_length]

theorem split_360_8_40_312 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 360) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 40) ∗
       ptsTo (p + 48#64) .full (bs.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 352) (by omega)]
  have hl1 : ((bs.drop 8).take 40).length = 40 := by simp [h]
  have hl2 : ((bs.drop 8).drop 40).length = 312 := by simp [h]
  conv_lhs => rhs; rw [(List.take_append_drop 40 (bs.drop 8)).symm]
  rw [ptsTo_append (addr := p + 8#64) (by rw [hl1, hl2]; decide), hl1,
    show (p + 8#64) + BitVec.ofNat 64 40 = p + 48#64 by bv_omega, List.drop_drop]

theorem split_ptsTo_word8 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 1 + n) (hbnd : 1 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs.head (by intro h; simp [h] at hlen; omega)) ∗
       ptsTo (p + 1#64) .full (bs.drop 1)) := by
  cases bs with
  | nil => simp at hlen; omega
  | cons b tl =>
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := [b]) (bs2 := tl)
      (by simp at hlen ⊢; omega)
    rw [List.singleton_append, show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl] at h
    simpa [ptsToU8] using h

theorem split_tail39_trust (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 39) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (bs.drop 4) 0) ∗
       ptsToU8 (p + 6#64) .full ((bs.drop 6).head (by intro h; have := congrArg List.length h; simp [hlen] at this)) ∗
       ptsToU32 (p + 7#64) .full (word32OfBytesLE (bs.drop 7) 0) ∗
       ptsToU32 (p + 11#64) .full (word32OfBytesLE (bs.drop 11) 0) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE (bs.drop 15) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (bs.drop 23) 0) ∗
       ptsToU64 (p + 31#64) .full (word64OfBytesLE (bs.drop 31) 0)) := by
  rw [split_ptsTo_word32 p (n := 35) (by omega),
    split_ptsTo_word16 (p + 4#64) (n := 33) (by simp [hlen]),
    split_ptsTo_word8 ((p + 4#64) + 2#64) (n := 32) (by simp [hlen]),
    split_ptsTo_word32 (((p + 4#64) + 2#64) + 1#64) (n := 28) (by simp [hlen]),
    split_ptsTo_word32 ((((p + 4#64) + 2#64) + 1#64) + 4#64) (n := 24) (by simp [hlen]),
    split_ptsTo_word64 (((((p + 4#64) + 2#64) + 1#64) + 4#64) + 4#64) (n := 16) (by simp [hlen]),
    split_ptsTo_word64 ((((((p + 4#64) + 2#64) + 1#64) + 4#64) + 4#64) + 8#64) (n := 8) (by simp [hlen]),
    split_ptsTo_word64 (((((((p + 4#64) + 2#64) + 1#64) + 4#64) + 4#64) + 8#64) + 8#64) (n := 0) (by simp [hlen]),
    show List.drop 8 (List.drop 8 (List.drop 8 (List.drop 4 (List.drop 4 (List.drop 1 (List.drop 2 (List.drop 4 bs))))))) = [] by simp [hlen],
    ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_tail36_u32_qwords4 (p : BitVec 64) {tail36 : List (BitVec 8)}
    (hlen : tail36.length = 36) :
    ptsTo p .full tail36 =
      (ptsToU32 p .full (word32OfBytesLE tail36 0) ∗
       ptsToU64 (p + 4#64) .full (word64OfBytesLE (tail36.drop 4) 0) ∗
       ptsToU64 (p + 12#64) .full (word64OfBytesLE (tail36.drop 12) 0) ∗
       ptsToU64 (p + 20#64) .full (word64OfBytesLE (tail36.drop 20) 0) ∗
       ptsToU64 (p + 28#64) .full (word64OfBytesLE (tail36.drop 28) 0)) := by
  rw [split_ptsTo_word32 p (n := 32) (by omega),
    split_ptsTo_word64 (p + 4#64) (n := 24) (by simp [hlen]),
    split_ptsTo_word64 ((p + 4#64) + 8#64) (n := 16) (by simp [hlen]),
    split_ptsTo_word64 (((p + 4#64) + 8#64) + 8#64) (n := 8) (by simp [hlen]),
    split_ptsTo_word64 ((((p + 4#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen]),
    show List.drop 8 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 4 tail36)))) = [] by simp [hlen],
    ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_tail40_4_16_16_4 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU128 (p + 4#64) .full (word128OfBytesLE (bs.drop 4) 0) ∗
       ptsToU128 (p + 20#64) .full (word128OfBytesLE (bs.drop 20) 0) ∗
       ptsToU32 (p + 36#64) .full (word32OfBytesLE (bs.drop 36) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) h,
    split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [h]),
    split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 4) (by simp [h]),
    split_ptsTo_word32 (((p + 4#64) + 16#64) + 16#64) (n := 0) (by simp [h]),
    show List.drop 4 (List.drop 16 (List.drop 16 (List.drop 4 bs))) = [] by simp [h],
    ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_u64_tail40_eq_u128x3 (p w0 : BitVec 64) {bs40 : List (BitVec 8)}
    (hl40 : bs40.length = 40) :
    (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full bs40) =
      (ptsToU128 p .full (word128OfBytesLE (leBytes64 w0 ++ bs40) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 16) 0) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE ((leBytes64 w0 ++ bs40).drop 32) 0)) := by
  have hl48 : (leBytes64 w0 ++ bs40).length = 48 := by simp [hl40]
  have happ := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := bs40)
    (by simp [hl40])).symm
  dsimp only [ptsToU64]
  rw [show (leBytes64 w0).length = 8 from rfl, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl] at happ
  rw [happ, split_ptsTo_word128 p (n := 32) hl48,
    split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [hl48]),
    split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [hl48]),
    show List.drop 16 (List.drop 16 (List.drop 16 (leBytes64 w0 ++ bs40))) = [] by simp [hl48],
    ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_104 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗ ptsTo (p + 8#64) .full ((bs.drop 8).take 16) ∗
       ptsTo (p + 24#64) .full ((bs.drop 24).take 16) ∗ ptsTo (p + 40#64) .full ((bs.drop 40).take 16) ∗
       ptsTo (p + 56#64) .full ((bs.drop 56).take 16) ∗ ptsTo (p + 72#64) .full ((bs.drop 72).take 16) ∗
       ptsTo (p + 88#64) .full ((bs.drop 88).take 16)) := by
  have step (k : Nat) : bs.drop k = (bs.drop k).take 16 ++ bs.drop (k + 16) := by
    rw [← List.drop_drop]; exact (List.take_append_drop 16 _).symm
  conv_lhs =>
    rw [(List.take_append_drop 8 bs).symm, step 8, step 24, step 40, step 56, step 72,
      show bs.drop 88 = (bs.drop 88).take 16 by rw [List.take_of_length_le (by simp [hl])]]
  repeat rw [ptsTo_append (by simp [hl])]
  simp only [List.length_take, List.length_drop, hl,
    show min 8 104 = 8 from rfl, show min 16 (104 - 8) = 16 from rfl,
    show min 16 (104 - 24) = 16 from rfl, show min 16 (104 - 40) = 16 from rfl,
    show min 16 (104 - 56) = 16 from rfl, show min 16 (104 - 72) = 16 from rfl,
    BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_104_words {bs : List (BitVec 8)} (hl : bs.length = 104) :
    ∃ (w0 : BitVec 64) (q1 q2 q3 q4 q5 q6 : BitVec 128),
      ∀ p : BitVec 64,
        ptsTo p .full bs =
          (ptsToU64 p .full w0 ∗
           ptsToU128 (p + 8#64) .full q1 ∗ ptsToU128 (p + 24#64) .full q2 ∗
           ptsToU128 (p + 40#64) .full q3 ∗ ptsToU128 (p + 56#64) .full q4 ∗
           ptsToU128 (p + 72#64) .full q5 ∗ ptsToU128 (p + 88#64) .full q6) := by
  refine ⟨word64OfBytesLE (bs.take 8) 0,
    word128OfBytesLE ((bs.drop 8).take 16) 0, word128OfBytesLE ((bs.drop 24).take 16) 0,
    word128OfBytesLE ((bs.drop 40).take 16) 0, word128OfBytesLE ((bs.drop 56).take 16) 0,
    word128OfBytesLE ((bs.drop 72).take 16) 0, word128OfBytesLE ((bs.drop 88).take 16) 0,
    fun p => ?_⟩
  dsimp only [ptsToU64, ptsToU128]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hl])]
  repeat rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl])]
  simp only [List.drop_zero, List.take_take, show min 8 8 = 8 from rfl, show min 16 16 = 16 from rfl]
  exact split_ptsTo_104 p hl

theorem sepExists_mul_elim {α : Type _} {P : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x ∗ R ⊢ Q) : (∃ₛ x, P x) ∗ R ⊢ Q :=
  Entails.trans (sepConj_mono_left R (sepExists_elim fun x => sepImp_intro (h x))) (sepImp_mp R Q)

theorem pure_mul_elim {φ : Prop} {P R Q : SepProp} (h : φ → P ∗ R ⊢ Q) :
    (⌜φ⌝ ∗ P) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

theorem ver_check_contra (sv : BitVec 32) (mv : BitVec 8)
    (heq : (if sv == 0#32 then 2#32 else sv) = mv.zeroExtend 32)
    (hne : (BitVec.truncate 32
      (if (sv == BitVec.truncate 32 0#64) = true
       then BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)
       else BitVec.zeroExtend 64 sv) != BitVec.zeroExtend 32 mv) = true) : False := by
  have htz (x : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x :=
    BitVec.eq_of_toNat_eq (by simp)
  by_cases h0 : (sv == 0#32) = true
  · simp only [h0, ↓reduceIte] at heq
    rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, h0] at hne
    simp only [↓reduceIte, show BitVec.truncate 32 2#64 = 2#32 from rfl, htz, heq] at hne; simp at hne
  · have h0f : (sv == 0#32) = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at heq
    rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, h0f] at hne
    simp only [Bool.false_eq_true, ↓reduceIte, htz, heq] at hne; simp at hne

/-! ## 3. Shared Sub-Atom, BLR, Runtime, Drop-Glue & Vtable Projectors -/

theorem reaches_mdp_blr {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {codeCtx ctx P Frame : SepProp} [SepPersistent codeCtx] [SepPersistent ctx]
    {spec : AbiSpec} (rb : MachineRegs) (cap : Nat) {post : BitVec 64 → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0) (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ (codeCtx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit rb.x30
        ((codeCtx ∗ ctx) ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ Frame) post) :
    Reaches onExit entry P post :=
  reaches_blr_call (AbiCallOk.mono_ctx (sepConj_elim_right codeCtx ctx) hok)
    hsp rfl hneed hpre hcont

theorem liftMdpSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat) (hok : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftSubSymOk (parentId := messageDecryptPrekeyClosureAtom.id) subAtom startOff hok

theorem liftMdpAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {tgtId : AtomId} {spec : AbiSpec}
    (subAtom : CodeAtom) (startOff : Nat) (hne : tgtId ≠ subAtom.id)
    (hok : AbiCallOk onExit (pl.atomAddr tgtId) ctx spec) :
    AbiCallOk onExit
      ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff).atomAddr tgtId)
      (CodeAtomLoaded subAtom
        (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff) ∗ ctx) spec :=
  liftSubAtomOk (parentId := messageDecryptPrekeyClosureAtom.id) subAtom startOff hok hne

theorem mdp_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

theorem ptsTo_drop_future_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (futPtr : BitVec 64) (sz pa sa : Nat) (hpl : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (LibsignalBinary.Proofs.Cli.RatchetDrop1.freeBlockNoRefundSpec
        m.Heap m.Block futPtr sz pa sa m.freeStackNeed) :=
  dealloc_no_refund_in_rt_ctx m futPtr sz pa sa hpl hrt hm

theorem mdp_drop_glue_ppi_noop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueProcessPrekeyImplAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]
  refine reaches_pure_4th fun ⟨hx0, hst⟩ => ?_; subst hx0
  have hcases : st = 0#8 ∨ st = 1#8 ∨ st = 2#8 := by
    have : st.toNat = 0 ∨ st.toNat = 1 ∨ st.toNat = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  rcases hcases with rfl | rfl | rfl <;> (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

theorem mdp_drop_glue_spe_val_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (rv : SpeRuntimeVal) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hspe : ctx ⊢ CodeAtomLoaded handshakeDropGlueSpeAtom pl)
    (hjt : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded handshakeDropGlueSpeJtAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail m.freeStackNeed) :=
  handshake_drop_glue_spe_val_raw_ok m selfPtr rv physAvail slotsAvail hven hspe hjt
    (fun ptr req => dealloc_no_refund_in_runtime_ctx m ptr req physAvail slotsAvail ⟨hpl, hven⟩ hrt hm)

private def mdpDropSsRemap : PlRemap :=
  { atoms := [
      (dropSessionStructureAtom.id, .atom handshakeDropGlueSessionStructureAtom.id 0),
      (dropChainAtom.id, .atom handshakeDropGlueChainAtom.id 0)] }

private theorem mdpDropSs_twin_ok :
    checkTwinCodeAtom mdpDropSsRemap
      handshakeDropGlueSessionStructureAtom dropSessionStructureAtom = true := by decide +kernel

private theorem mdpDropChain_twin_ok :
    checkTwinCodeAtom mdpDropSsRemap handshakeDropGlueChainAtom dropChainAtom = true := by
  decide +kernel

theorem mdp_drop_glue_session_structure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsess : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl)
    (hchain : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  have hok := drop_glue_session_structure_code_ok (mdpDropSsRemap.liftMallocng m)
    selfPtr sd pa sa
    ⟨mdpDropSsRemap.apply_no_veneers hven,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hpl hrt hm⟩
    (ctx_codeAtomLoaded_of_checkTwin hsess mdpDropSs_twin_ok)
    (ctx_codeAtomLoaded_of_checkTwin hchain mdpDropChain_twin_ok)
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec
      m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by dsimp [LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec,
        dropGlueSessionStructureSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (abiCallOk_of_twin_entry (m := mdpDropSsRemap) (aSrc := handshakeDropGlueSessionStructureAtom)
      (aDst := dropSessionStructureAtom) (by decide) hok)

theorem exit_outerSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) {P Q : SepProp} {post : BitVec 64 → SepProp}
    {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr handshakeDecryptPrekeyAtom.id + targetOff)
    [hd : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.HasCtx ctx P]
    [hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + targetOff)
      (ctx ∗ Q) post) : Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

local macro "def_vt_slot" nm:ident vt:ident off:term:arg sym:ident : command => `(
  theorem $nm {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
      ctx ⊢ ptsToU64 (pl.atomAddr ($vt).id + $off) .discarded (pl.symAddr $sym) :=
    Entails.trans h (by unfold StoresTraitVtablesLoaded; exact pure_sepConj_elim_left fun _ => by sep_cancel))

def_vt_slot vt_slot_load_session_of_vt sessionStoreVtAtom 24#64 loadSessionSym
def_vt_slot vt_slot_store_session_of_vt sessionStoreVtAtom 32#64 storeSessionSym
def_vt_slot vt_slot_get_id_kp_of_vt identityStoreVtAtom 24#64 getIdentityKeyPairSym
def_vt_slot vt_slot_get_local_reg_of_vt identityStoreVtAtom 32#64 getLocalRegistrationIdSym
def_vt_slot vt_slot_save_id_of_vt identityStoreVtAtom 40#64 saveIdentitySym
def_vt_slot vt_slot_is_trusted_id_of_vt identityStoreVtAtom 48#64 isTrustedIdentitySym
def_vt_slot vt_slot_get_opk_of_vt preKeyStoreVtAtom 24#64 getPreKeySym
def_vt_slot vt_slot_get_spk_of_vt signedPreKeyStoreVtAtom 24#64 getSignedPreKeySym
def_vt_slot vt_slot_get_kpk_of_vt kyberPreKeyStoreVtAtom 24#64 getKyberPreKeySym
def_vt_slot vt_slot_mark_kpk_of_vt kyberPreKeyStoreVtAtom 40#64 markKyberPreKeyUsedSym

macro "mdp_bind_call" rb0:term:arg hsimdIn:term:arg r:ident hcs:ident hsimdOut:ident : tactic =>
  `(tactic| (
    sym_bind_regs $r:ident; have $hcs:ident := ‹CalleeSavedPreserved _ _›
    have $hsimdOut:ident : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.SimdV10To15Eq $rb0 $r :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.simdV10To15Eq_upd
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.simdV10To15Eq_step $hsimdIn $hcs)))

macro "mdp_bind_upd" rb0:term:arg hsimdIn:term:arg r:ident hsimdOut:ident : tactic =>
  `(tactic| (
    sym_bind_regs $r:ident
    have $hsimdOut:ident : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.SimdV10To15Eq $rb0 $r :=
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.simdV10To15Eq_upd $hsimdIn))

macro "exit_mdp_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

macro "mdp_cond_dealloc" m:term:arg hpl:term:arg hrt:term:arg hm:term:arg
    subAtom:term:arg off:term:arg cap:ident hcap63:term:arg bufPtr:term:arg
    pa:term:arg sa:term:arg : tactic => `(tactic|
  ((try dsimp only [OptBlockOwn, ptsToU64])
   cases $cap:ident with
   | zero =>
     simp only [↓reduceIte, emp_sepConj]
     sym_steps 1; (try sym_pack_post); (try (sym_steps 1; sym_pack_post))
   | succ c =>
     have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 :=
       (cap64_zero_iff $hcap63).not.mpr (Nat.succ_ne_zero c)
     simp only [Nat.succ_ne_zero, ↓reduceIte]; (try sym_steps); sym_branch hz
     · exact False.elim (hnz (by simpa using hz))
     · sym_steps
       sym_call (liftMdpSymOk $subAtom $off
         (ptsTo_drop_future_dealloc $m $bufPtr (c + 1) $pa $sa $hpl $hrt $hm))
       (try dsimp only [ptsToU64]); sym_pack_post))

macro "mdp_fut_drop_noop" pl:term:arg ctx:term:arg subAtom:term:arg off:term:arg
    rPre:term:arg spF:term:arg rem:term:arg hspF_al:term:arg
    callOff:num endOff:term:arg hnoop:term:arg
    rD:ident hcsD:ident : tactic => `(tactic|
  refine LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b.reaches_step_sub
    $ctx $subAtom $off $rPre $spF $rem
    (pcEnd := (shiftAtomPl $pl messageDecryptPrekeyClosureAtom.id
      ($subAtom).id $off).atomAddr ($subAtom).id + $endOff)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps to $callOff; sym_step; sym_bind_regs rCD
        refine reaches_mdp_blr rCD $rem $hnoop $hspF_al
          (by dsimp [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.noopRetSpec]; omega)
          (by rw [show rCD.sp = $spF from rfl]
              dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.noopRetSpec]
              sep_frame; exact Entails.rfl) fun rD1 _ => ?_
        rw [show rCD.sp = $spF from rfl]
        dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.noopRetSpec]
        sym_pack_post)
    fun $rD:ident $hcsD:ident => ?_)

set_option hygiene false in
macro "mdp_fut_drop_and_free" pl:term:arg ctx:term:arg subAtom:term:arg off:term:arg
    m:term:arg rb0:term:arg rPre:term:arg hsimdPre:term:arg spF:term:arg rem:term:arg
    hspF_al:term:arg callOff:num endOff:term:arg hnoop:term:arg
    futPtr:term:arg sz:term:arg pa:term:arg sa:term:arg
    hpl:term:arg hrt:term:arg hm:term:arg
    rD:ident hcsD:ident rF:ident hcsF:ident hsimdF:ident : tactic => `(tactic| (
  mdp_fut_drop_noop $pl $ctx $subAtom $off $rPre $spF $rem $hspF_al
    $callOff $endOff $hnoop $rD $hcsD
  have hsimdD_ : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.SimdV10To15Eq $rb0 $rD :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.simdV10To15Eq_step $hsimdPre $hcsD
  sym_regs
  have hfree_rem_ : ($m).freeStackNeed ≤ $rem := by omega
  sym_steps
  sym_call (liftMdpSymOk $subAtom $off
    (ptsTo_drop_future_dealloc $m $futPtr $sz $pa $sa $hpl $hrt $hm))
  mdp_bind_call $rb0 hsimdD_ $rF $hcsF $hsimdF))

set_option hygiene false in
macro "mdp_unpack_spk_vecs" block:term:arg sret:term:arg rec:term:arg : tactic => `(tactic| (
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.PollReadySignedPreKeyResultOwn,
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Spk_, _, hl4Spk_⟩
  refine LibsignalBinary.Proofs.Cli.RatchetEncrypt3.reaches_apply_sub
    (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b.unpack_vecU8_full
      $block $sret ($rec).publicKey) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine LibsignalBinary.Proofs.Cli.RatchetEncrypt3.reaches_apply_sub
    (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b.unpack_vecU8_full
      $block ($sret + 24#64) ($rec).privateKey) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine LibsignalBinary.Proofs.Cli.RatchetEncrypt3.reaches_apply_sub
    (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b.unpack_vecU8_full
      $block ($sret + 48#64) ($rec).signature) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b.cap64_not_niche hcapPub63))

set_option hygiene false in
macro "mdp_clone_vec" m:term:arg rb0:term:arg hpl:term:arg hrt:term:arg
    hm:term:arg hrts:term:arg hmax:term:arg subAtom:term:arg off:term:arg
    bs:term:arg srcPtr:term:arg hlo:term:arg hlenMod:term:arg
    pa:term:arg sa:term:arg hsimdIn:term:arg
    rA:ident hoNe:ident hoBnd:ident rM:ident hsimdOut:ident
    hcsS:ident hcsA:ident hcsM:ident : tactic => `(tactic| (
  sym_steps
  sym_call (liftMdpSymOk $subAtom $off (($hrts).rust_no_alloc_shim_ok $hrt))
  sym_bind_regs rS_; have $hcsS:ident := ‹CalleeSavedPreserved _ _›
  have hsimdS_ : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.SimdV10To15Eq $rb0 rS_ :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.simdV10To15Eq_upd
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.simdV10To15Eq_step $hsimdIn $hcsS)
  sym_steps
  have hal_p : 1 ≤ (BitVec.ofNat 64 ($bs).length).toNat ∧
      (BitVec.ofNat 64 ($bs).length).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 ($bs).length).toNat ∧
      mallocPhysCost (BitVec.ofNat 64 ($bs).length).toNat ≤ $pa ∧
      mallocSlotsCost (BitVec.ofNat 64 ($bs).length).toNat ≤ $sa := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨$hlo, $hmax _ (by omega), by decide, $hlo, by omega, by omega⟩
  sym_call (liftMdpSymOk $subAtom $off (($hrts).rust_alloc_ok $m $pa $sa $hrt $hm))
  sym_bind_regs $rA:ident; have $hcsA:ident := ‹CalleeSavedPreserved _ _›
  have hsimdA_ : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.SimdV10To15Eq $rb0 $rA :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.simdV10To15Eq_upd
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.simdV10To15Eq_step hsimdS_ $hcsA)
  rw [$hlenMod:term]
  refine Reaches.assert_pure
    (φ := ($rA).x0 ≠ 0#64 ∧ ($rA).x0.toNat % 16 = 0 ∧
      ($rA).x0.toNat + ($bs).length ≤ Arm64.USER_VA_LIMIT ∧
      ($rA).x0.toNat + ($bs).length ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨$hoNe:ident, _, _, $hoBnd:ident⟩ => ?_
  sym_branch hoom_
  · exact False.elim ($hoNe (beq_iff_eq.mp hoom_))
  sym_steps
  have hmc_len : ($bs).length = (BitVec.ofNat 64 ($bs).length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmc_dst : ($rA).x0.toNat + (BitVec.ofNat 64 ($bs).length).toNat ≤ 2 ^ 64 := by
    rw [← hmc_len]; exact $hoBnd
  have hmc_src : ($srcPtr).toNat + (BitVec.ofNat 64 ($bs).length).toNat ≤ 2 ^ 64 := by
    rw [← hmc_len]; omega
  sym_call (liftMdpSymOk $subAtom $off (mdp_memcpy_uninit_ok .full $bs $hpl $hrt))
  sym_bind_regs $rM:ident; have $hcsM:ident := ‹CalleeSavedPreserved _ _›
  have $hsimdOut:ident : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.SimdV10To15Eq $rb0 $rM :=
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.simdV10To15Eq_upd
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.simdV10To15Eq_step hsimdA_ $hcsM)))

/-! ## 4. Half-Borrow `PreKeyRecord` Helpers -/

theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := by
  intro h
  have hq : Qp.half.val = Qp.full.val :=
    congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs =
      (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _; rw [Qp.full_eq_half_add_half, ptsTo_split_own]

theorem ptsTo_half_merge_agree {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr (.own Qp.half) bs1 ∗ ptsTo addr (.own Qp.half) bs2) ⊢
      ⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2 := by
  refine Entails.trans (extract_pers (ptsTo_agree hlen)) (pure_sepConj_elim_left fun heq => ?_)
  subst heq; refine pure_sepConj_intro_left rfl ?_; rw [ptsTo_half_split]; exact Entails.rfl

theorem ptsToU64_half_merge_agree {addr w1 w2 : BitVec 64} :
    (ptsToU64 addr (.own Qp.half) w1 ∗ ptsToU64 addr (.own Qp.half) w2) ⊢
      ⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2 := by
  unfold ptsToU64
  refine Entails.trans (ptsTo_half_merge_agree (by simp)) (pure_sepConj_elim_left fun heq => ?_)
  exact pure_sepConj_intro_left
    (by simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
      congrArg (fun bs => word64OfBytesLE bs 0) heq) Entails.rfl

@[expose] def PreKeyRecHalfWitness (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    (capPub : Nat) (pubPtr : BitVec 64) (pubBs : List (BitVec 8))
    (capPriv : Nat) (privPtr : BitVec 64) (privBs : List (BitVec 8))
    (opkId : BitVec 32) (pad4 : List (BitVec 8)) : SepProp :=
  ptsToU64 recPtr (.own Qp.half) (BitVec.ofNat 64 capPub) ∗
  ptsToU64 (recPtr + 8#64) (.own Qp.half) pubPtr ∗
  ptsToU64 (recPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 pubBs.length) ∗
  ptsTo pubPtr (.own Qp.half) pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
  ptsToU64 (recPtr + 24#64) (.own Qp.half) (BitVec.ofNat 64 capPriv) ∗
  ptsToU64 (recPtr + 32#64) (.own Qp.half) privPtr ∗
  ptsToU64 (recPtr + 40#64) (.own Qp.half) (BitVec.ofNat 64 privBs.length) ∗
  ptsTo privPtr (.own Qp.half) privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
  ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)

theorem vec_borrow_half (block : BitVec 64 → Nat → SepProp)
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap)
    (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr (.own Qp.half) bs := by
  dsimp only [ptsToU64]
  rw [ptsTo_half_split hdrPtr, ptsTo_half_split (hdrPtr + 8#64),
    ptsTo_half_split (hdrPtr + 16#64), ptsTo_half_split bufPtr]
  have hbody : ptsTo bufPtr (.own Qp.half) bs =
      (if cap = 0 then emp else ptsTo bufPtr (.own Qp.half) bs ∗
        (if Dfrac.own Qp.half = Dfrac.full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) := by
    cases cap with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, ptsTo_nil]
    | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  have hpack :
      (ptsTo hdrPtr (.own Qp.half) (leBytes64 (BitVec.ofNat 64 cap)) ∗
       ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 bufPtr) ∗
       ptsTo (hdrPtr + 16#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
       ptsTo bufPtr (.own Qp.half) bs) ⊢ RustVecU8Own block hdrPtr (.own Qp.half) bs := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [pure_eq_emp ⟨hhdr, hle, hc63, hne, hbnd⟩, emp_sepConj, ← hbody]
    dsimp only [ptsToU64]; sep_perm
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

theorem reaches_vec_unborrow_to_opt {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp} (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢
      (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
       ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
       ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
       ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
       ptsTo bufPtr (.own Qp.half) bs ∗ VecTailOwn block bufPtr bs.length cap) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit hdrPtr 24 ∗ OptBlockOwn block bufPtr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RustVecU8Own]
  sym_open_inv as ⟨cap', bufPtr', _, hle', _, _, _⟩
  have hbody :
      (if cap' = 0 then emp else ptsTo bufPtr' (.own Qp.half) bs ∗
        (if Dfrac.own Qp.half = Dfrac.full then
          ptsToUninit (bufPtr' + BitVec.ofNat 64 bs.length) (cap' - bs.length) ∗ block bufPtr' cap'
        else emp)) = ptsTo bufPtr' (.own Qp.half) bs := by
    cases cap' with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, ptsTo_nil]
    | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  rw [hbody]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr) (w1 := BitVec.ofNat 64 cap') (w2 := BitVec.ofNat 64 cap)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 8#64) (w1 := bufPtr') (w2 := bufPtr)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 16#64)
    (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr => ?_
  subst hptr; sep_rw [ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl]
  sym_reclaim hdrPtr, 24
  exact reaches_forget_vec_to_opt block bufPtr' bs cap hle hbnd
    (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_cancel) hk)

theorem preKeyRecord_borrow_half (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64}
    {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    (hrec : recPtr.toNat + 56 ≤ 2 ^ 64) (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hcapPub63 : capPub < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hcapPriv63 : capPriv < 2 ^ 63)
    (hpriv_ne : privPtr ≠ 0#64) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64) :
    (ptsToU64 recPtr .full (BitVec.ofNat 64 capPub) ∗ ptsToU64 (recPtr + 8#64) .full pubPtr ∗
     ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 pubBs.length) ∗
     ptsTo pubPtr .full pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
     ptsToU64 (recPtr + 24#64) .full (BitVec.ofNat 64 capPriv) ∗ ptsToU64 (recPtr + 32#64) .full privPtr ∗
     ptsToU64 (recPtr + 40#64) .full (BitVec.ofNat 64 privBs.length) ∗
     ptsTo privPtr .full privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
     ptsTo (recPtr + 48#64) .full (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
      PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4 := by
  have hv1 := vec_borrow_half block (hdrPtr := recPtr) (by omega) hpub_le hcapPub63 hpub_ne hpub_bnd
  have hv2 := vec_borrow_half block (hdrPtr := recPtr + 24#64) (by bv_omega)
    hpriv_le hcapPriv63 hpriv_ne hpriv_bnd
  rw [ptsTo_half_split (recPtr + 48#64) (leBytes32 opkId ++ pad4)]
  have hid_sp : ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4) =
      (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗ ptsTo (recPtr + 52#64) (.own Qp.half) pad4) := by
    have hp := ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half)
      (bs1 := leBytes32 opkId) (bs2 := pad4) (by simp [hl4])
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  have hpack :
      (RustVecU8Own block recPtr (.own Qp.half) pubBs ∗
       RustVecU8Own block (recPtr + 24#64) (.own Qp.half) privBs ∗
       ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId := by
    rw [hid_sp]; unfold PreKeyRecordOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨hrec, hl4⟩, emp_sepConj]; sep_perm
  unfold PreKeyRecHalfWitness; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 ⊢
  sep_rw [hv1]; sep_rw [hv2]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

theorem reaches_preKeyRecord_unborrow {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64}
    {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32} {post : BitVec 64 → SepProp}
    (hl4 : pad4.length = 4) (hpub_le : pubBs.length ≤ capPub) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64)
    (hperm : P ⊢
      (PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
       PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit recPtr 56 ∗ OptBlockOwn block pubPtr capPub ∗ OptBlockOwn block privPtr capPriv ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [PreKeyRecordOwn, PreKeyRecHalfWitness]; sym_open_inv as ⟨pad4', _, hl4'⟩
  have hid_jn : (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗ ptsTo (recPtr + 52#64) (.own Qp.half) pad4') =
      ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4') := by
    have hp := (ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half)
      (bs1 := leBytes32 opkId) (bs2 := pad4') (by simp [hl4'])).symm
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc, BitVec.reduceAdd] using hp
  sep_rw [Entails.of_eq hid_jn]
  sep_rw [ptsTo_half_merge_agree (addr := recPtr + 48#64)
    (bs1 := leBytes32 opkId ++ pad4') (bs2 := leBytes32 opkId ++ pad4) (by simp [hl4', hl4])]
  refine reaches_vec_unborrow_to_opt block recPtr pubPtr capPub pubBs hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_to_opt block (recPtr + 24#64) privPtr capPriv privBs
    hpriv_le hpriv_bnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_reclaim recPtr, 56; exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 5. Protocol Structure Lenses, Packers, Budgets & Outer Helpers -/

theorem sessionStructure_regIds_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (remReg locReg : BitVec 32) :
    SessionStructureOwn block ptr .full sd ⊢
      ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗
      ((ptsToU32 (ptr + 0x150#64) .full remReg ∗ ptsToU32 (ptr + 0x154#64) .full locReg) -∗
        SessionStructureOwn block ptr .full
          { sd with remoteRegistrationId := remReg, localRegistrationId := locReg }) := by
  unfold SessionStructureOwn; refine pure_sepConj_elim_left fun hbnd => ?_
  let Rest :=
    RustVecU8Own block ptr .full sd.localIdentityPublic ∗
    RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
    RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
    VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
    RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
    RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
    OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
    OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
    OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
    ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  dsimp only [Rest]; rw [pure_eq_emp hbnd, emp_sepConj]; sep_perm

theorem pksm_focus_idKey (block : BitVec 64 → Nat → SepProp)
    (ctPtr : BitVec 64) (dq : Dfrac) (pm : PreKeySignalMessage)
    (ia : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗
      (IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey -∗
        PreKeySignalMessageOwn block ctPtr dq pm ia) := by
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
  let Rest :=
    SignalMessageOwn block ctPtr dq pm.message ia ∗
    OptPreKeyIdAt (ctPtr + 0x78#64) dq pm.preKeyId ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dq pm.serialized ∗
    OptKyberPayloadOwn block (ctPtr + 0x90#64) dq pm.kyberPayload ∗
    PublicKeyAt (ctPtr + 0xa8#64) dq pm.baseKey ∗
    ptsToU32 (ctPtr + 0xe8#64) dq pm.registrationId ∗
    ptsToU32 (ctPtr + 0xec#64) dq pm.signedPreKeyId ∗
    ptsToU8 (ctPtr + 0xf0#64) dq pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dq pad7
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ IdentityKeyAt (ctPtr + 0xc8#64) dq pm.identityKey ∗ Rest)
    (sepConj_mono_right _ (sepImp_intro ?_))
  dsimp only [Rest]; refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem reaches_pksm_bound_248 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ctPtr : BitVec 64} {dq : Dfrac}
    {pm : PreKeySignalMessage} {ia : Option (List (BitVec 8))} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R)
    (hk : ctPtr.toNat + 248 ≤ 2 ^ 64 →
      Reaches onExit pc (PreKeySignalMessageOwn block ctPtr dq pm ia ∗ R) post) :
    Reaches onExit pc P post := by
  have hextract : PreKeySignalMessageOwn block ctPtr dq pm ia ⊢
      ⌜ctPtr.toNat + 248 ≤ 2 ^ 64⌝ ∗ PreKeySignalMessageOwn block ctPtr dq pm ia := by
    unfold PreKeySignalMessageOwn
    refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun hp => ?_
    refine pure_sepConj_intro_left hp.1 (Entails.trans ?_ (sepExists_intro _ pad7))
    exact pure_sepConj_intro_left hp Entails.rfl
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R hextract)) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

theorem relocHead_pollReadyVecResult (block : BitVec 64 → Nat → SepProp)
    (pt : List (BitVec 8)) (src dst : BitVec 64) (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    PollReadyVecResultOwn block src (some pt) ⊢
      ∃ₛ (w0 : BitVec 64) (bs40 : List (BitVec 8)),
        ⌜w0 ≠ (0#64 - 3#64) ∧ bs40.length = 40⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full bs40 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs40) -∗
          PollReadyVecResultOwn block dst (some pt)) := by
  unfold PollReadyVecResultOwn
  refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
  have hrel40 := reloc_pair (reloc_vecU8 block .full pt)
    (reloc_ptsTo_len .full tail16 16 ht16) (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hrel40 ⊢
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl,
    show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
    show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hrel40
  refine Entails.trans (sepConj_mono_right _ hrel40) ?_
  rw [AtomSep.sepExists_sepConj_right]
  refine Entails.trans ?_ (sepExists_intro _ resultOkNeg2Word)
  refine AtomSep.sepExists_mono fun bs40 => ?_
  let W := ptsTo (dst + 8#64) .full bs40 -∗
    (RustVecU8Own block (dst + 8#64) .full pt ∗ ptsTo (dst + 32#64) .full tail16)
  have hp : (ptsToU64 src .full resultOkNeg2Word ∗
      (⌜bs40.length = 24 + 16⌝ ∗ ptsTo (src + 8#64) .full bs40 ∗ W)) =
      (⌜bs40.length = 40⌝ ∗ ptsToU64 src .full resultOkNeg2Word ∗
       ptsTo (src + 8#64) .full bs40 ∗ W) := by simp only [Nat.reduceAdd]; sep_perm
  rw [hp]; refine pure_sepConj_elim_left fun hl40 => pure_sepConj_intro_left ⟨by decide, hl40⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp2 : (W ∗ (ptsToU64 dst .full resultOkNeg2Word ∗ ptsTo (dst + 8#64) .full bs40)) =
      (ptsToU64 dst .full resultOkNeg2Word ∗ (W ∗ ptsTo (dst + 8#64) .full bs40)) := by sep_perm
  rw [hp2]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hdst, ht16⟩, emp_sepConj]; sep_perm

theorem pack_empty_session_record (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tail336 : List (BitVec 8)) (hlt : p.toNat + 368 ≤ 2 ^ 64) (hl336 : tail336.length = 336) :
    (ptsTo p .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (p + 16#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + 32#64) .full tail336) ⊢ SessionRecordRawOwn block p .full [] none := by
  rw [mdp_ptsTo_pair64_split p 0#64 8#64, mdp_ptsTo_pair64_split (p + 16#64) 0#64 vecNoneNicheWord]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hvv : (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗
      ptsToU64 (p + 16#64) .full 0#64) ⊢ RustVecVecU8Own block p .full [] := by
    unfold RustVecVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
    rw [pure_eq_emp ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      emp_sepConj]
    simp only [↓reduceIte, sepConj_emp, List.length_nil]; sep_perm
  have hopt : (ptsToU64 (p + 24#64) .full vecNoneNicheWord ∗ ptsTo (p + 32#64) .full tail336) ⊢
      OptSessionStructureOwn block (p + 0x18#64) .full none := by
    dsimp only [OptSessionStructureOwn]; refine Entails.trans ?_ (sepExists_intro _ tail336)
    rw [pure_eq_emp ⟨by bv_omega, hl336⟩, emp_sepConj,
      show (p + 0x18#64) + 8#64 = p + 32#64 by bv_omega, show p + 0x18#64 = p + 24#64 from rfl]
    exact Entails.rfl
  dsimp only [SessionRecordRawOwn]; rw [pure_eq_emp hlt, emp_sepConj]
  exact Entails.trans (by sep_perm) (sepConj_mono hvv hopt)

theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hpos : 1 ≤ bs.length)
    (hlt63 : bs.length < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢ RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ bs.length); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl _, hlt63, hbuf_ne, hbuf_bnd⟩, emp_sepConj]
  simp only [show bs.length ≠ 0 by omega, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj]
  exact Entails.rfl

theorem pack_rustVecU8_orig {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {c : Nat} {bs : List (BitVec 8)}
    (hh : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ c) (h63 : c < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + c ≤ 2 ^ 64) (hcnz : c ≠ 0) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block bufPtr c) ⊢
      RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hh, hle, h63, hne, hbnd⟩, emp_sepConj]; simp only [hcnz, ↓reduceIte]; exact Entails.rfl

theorem pack_vecProtoChain_nil {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 8#64 ∗
     ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢ VecProtoChainOwn block hdrPtr .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hhdr, by decide, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
  simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl

theorem pack_vecProtoChain_nil_orig {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {c : Nat} (hh : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hle : ([] : List ProtoChainData).length ≤ c) (h63 : c < 2 ^ 63) (h104 : 104 * c < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 8 = 0) (hbnd : bufPtr.toNat + 104 * c ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗
     (if c = 0 then emp else
       ProtoChainSliceOwn block bufPtr .full [] ∗
       ptsToUninit (bufPtr + 0#64) (104 * (c - 0)) ∗ block bufPtr (104 * c))) ⊢
      VecProtoChainOwn block hdrPtr .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hh, hle, h63, h104, hne, hal, hbnd⟩, emp_sepConj]
  simp only [List.length_nil, Nat.mul_zero, ↓reduceIte]; exact Entails.rfl

theorem pack_optPendingPreKey_none {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {w8 w16 w32 : BitVec 64} {w24 w28 w40 : BitVec 32}
    {pad4 : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (hl4 : pad4.length = 4) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 8#64) .full w8 ∗
     ptsToU64 (p + 16#64) .full w16 ∗ ptsToU32 (p + 24#64) .full w24 ∗
     ptsToU32 (p + 28#64) .full w28 ∗ ptsToU64 (p + 32#64) .full w32 ∗
     ptsToU32 (p + 40#64) .full w40 ∗ ptsTo (p + 44#64) .full pad4) ⊢
    OptPendingPreKeyOwn block p .full none := by
  let bs40 := (((((leBytes64 w8 ++ leBytes64 w16) ++ leBytes32 w24) ++
    leBytes32 w28) ++ leBytes64 w32) ++ leBytes32 w40) ++ pad4
  have hjoin : (ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
      ptsToU32 (p + 24#64) .full w24 ∗ ptsToU32 (p + 28#64) .full w28 ∗
      ptsToU64 (p + 32#64) .full w32 ∗ ptsToU32 (p + 40#64) .full w40 ∗
      ptsTo (p + 44#64) .full pad4) = ptsTo (p + 8#64) .full bs40 := by
    dsimp only [ptsToU64, ptsToU32, bs40]; repeat rw [ptsTo_append (addr := p + 8#64) (by simp [hl4])]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hjoin]; unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ bs40)
  rw [pure_eq_emp ⟨hp, by simp [bs40, hl4]⟩, emp_sepConj]; exact Entails.rfl

theorem pack_optPendingPreKey_none_orig {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {t40 : List (BitVec 8)} (hb : p.toNat + 48 ≤ 2 ^ 64) (hl : t40.length = 40) :
    (ptsToU64 p .full (-1#64) ∗ ptsTo (p + 8#64) .full t40) ⊢
      OptPendingPreKeyOwn block p .full none := by
  unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ t40)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

theorem pack_optPendingKyber_none {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {w8 w16 : BitVec 64} {w24 : BitVec 32} {pad4 : List (BitVec 8)}
    (hp : p.toNat + 32 ≤ 2 ^ 64) (hl4 : pad4.length = 4) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 8#64) .full w8 ∗
     ptsToU64 (p + 16#64) .full w16 ∗ ptsToU32 (p + 24#64) .full w24 ∗
     ptsTo (p + 28#64) .full pad4) ⊢ OptPendingKyberOwn block p .full none := by
  let bs24 := ((leBytes64 w8 ++ leBytes64 w16) ++ leBytes32 w24) ++ pad4
  have hjoin : (ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
      ptsToU32 (p + 24#64) .full w24 ∗ ptsTo (p + 28#64) .full pad4) =
      ptsTo (p + 8#64) .full bs24 := by
    dsimp only [ptsToU64, ptsToU32, bs24]; repeat rw [ptsTo_append (addr := p + 8#64) (by simp [hl4])]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [hjoin]; unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ bs24)
  rw [pure_eq_emp ⟨hp, by simp [bs24, hl4]⟩, emp_sepConj]; exact Entails.rfl

theorem pack_optPendingKyber_none_orig {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {t24 : List (BitVec 8)} (hb : p.toNat + 32 ≤ 2 ^ 64) (hl : t24.length = 24) :
    (ptsToU64 p .full (-1#64) ∗ ptsTo (p + 8#64) .full t24) ⊢
      OptPendingKyberOwn block p .full none := by
  unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ t24)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

/-- Shared packer for a freshly cloned `SessionStructureOwn` at `p` (used by
both `Bug33DecryptPrekey4` and `WeakStateDecryptPrekey3a`). -/
theorem mdp_pack_cloned_ss {block : BitVec 64 → Nat → SepProp}
    {p o1 o2 o3 o4 o5 wPpk8 wPpk32 wPkp8 : BitVec 64}
    {wPpk24 wPpk28 wPpk40 wPkp24 : BitVec 32}
    {bsSc pPpk pPkp : List (BitVec 8)} {sc : ProtoChainData} {bobSd : ProtoSessionData}
    (hp_bnd : p.toNat + 344 ≤ 2 ^ 64)
    (hsc_s : bobSd.senderChain = some sc) (hrc_n : bobSd.receiverChains = [])
    (hppk_n : bobSd.pendingPreKey = none) (hpkp_n : bobSd.pendingKyberPreKey = none)
    (h1_lo : 1 ≤ bobSd.localIdentityPublic.length) (h1_63 : bobSd.localIdentityPublic.length < 2 ^ 63)
    (h2_lo : 1 ≤ bobSd.remoteIdentityPublic.length) (h2_63 : bobSd.remoteIdentityPublic.length < 2 ^ 63)
    (h3_lo : 1 ≤ bobSd.rootKey.length) (h3_63 : bobSd.rootKey.length < 2 ^ 63)
    (h4_lo : 1 ≤ bobSd.aliceBaseKey.length) (h4_63 : bobSd.aliceBaseKey.length < 2 ^ 63)
    (h5_lo : 1 ≤ bobSd.pqRatchetState.length) (h5_63 : bobSd.pqRatchetState.length < 2 ^ 63)
    (ho1_ne : o1 ≠ 0#64) (ho1_bnd : o1.toNat + bobSd.localIdentityPublic.length ≤ 2 ^ 64)
    (ho2_ne : o2 ≠ 0#64) (ho2_bnd : o2.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64)
    (ho3_ne : o3 ≠ 0#64) (ho3_bnd : o3.toNat + bobSd.rootKey.length ≤ 2 ^ 64)
    (ho4_ne : o4 ≠ 0#64) (ho4_bnd : o4.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64)
    (ho5_ne : o5 ≠ 0#64) (ho5_bnd : o5.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64)
    (huPpk : pPpk.length = 4) (huPkp : pPkp.length = 4) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 bobSd.localIdentityPublic.length)) ∗
     ptsTo (p + 0x8#64) .full (leBytes64 o1) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.localIdentityPublic.length)) ∗
     ptsTo o1 .full bobSd.localIdentityPublic ∗ block o1 bobSd.localIdentityPublic.length ∗
     ptsTo (p + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 o2) ∗
     ptsTo (p + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
     ptsTo o2 .full bobSd.remoteIdentityPublic ∗ block o2 bobSd.remoteIdentityPublic.length ∗
     ptsTo (p + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length)) ∗
     ptsTo (p + 0x38#64) .full (leBytes64 o3) ∗
     ptsTo (p + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length)) ∗
     ptsTo o3 .full bobSd.rootKey ∗ block o3 bobSd.rootKey.length ∗
     ptsTo (p + 0x48#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x50#64) .full (leBytes64 8#64) ∗
     ptsTo (p + 0x58#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.aliceBaseKey.length)) ∗
     ptsTo (p + 0x68#64) .full (leBytes64 o4) ∗
     ptsTo (p + 0x70#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.aliceBaseKey.length)) ∗
     ptsTo o4 .full bobSd.aliceBaseKey ∗ block o4 bobSd.aliceBaseKey.length ∗
     ptsTo (p + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.pqRatchetState.length)) ∗
     ptsTo (p + 0x80#64) .full (leBytes64 o5) ∗
     ptsTo (p + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.pqRatchetState.length)) ∗
     ptsTo o5 .full bobSd.pqRatchetState ∗ block o5 bobSd.pqRatchetState.length ∗
     ptsTo (p + 0x90#64) .full bsSc ∗
     (ptsTo (p + 0x90#64) .full bsSc -∗ ProtoChainOwn block (p + 0x90#64) .full sc) ∗
     ptsTo (p + 0xf8#64) .full (leBytes64 (-1#64)) ∗ ptsTo (p + 0x100#64) .full (leBytes64 wPpk8) ∗
     ptsTo (p + 0x108#64) .full (leBytes64 (-1#64)) ∗
     ptsTo (p + 0x110#64) .full (leBytes32 wPpk24) ∗ ptsTo (p + 0x114#64) .full (leBytes32 wPpk28) ∗
     ptsTo (p + 0x118#64) .full (leBytes64 wPpk32) ∗ ptsTo (p + 0x120#64) .full (leBytes32 wPpk40) ∗
     ptsTo (p + 0x124#64) .full pPpk ∗
     ptsTo (p + 0x128#64) .full (leBytes64 (-1#64)) ∗ ptsTo (p + 0x130#64) .full (leBytes64 wPkp8) ∗
     ptsTo (p + 0x138#64) .full (leBytes64 (-1#64)) ∗
     ptsTo (p + 0x140#64) .full (leBytes32 wPkp24) ∗ ptsTo (p + 0x144#64) .full pPkp ∗
     ptsTo (p + 0x148#64) .full (leBytes32 bobSd.sessionVersion) ∗
     ptsTo (p + 0x14c#64) .full (leBytes32 bobSd.previousCounter) ∗
     ptsTo (p + 0x150#64) .full (leBytes64 (regIdWord bobSd))) ⊢
    SessionStructureOwn block p .full bobSd := by
  unfold SessionStructureOwn
  rw [pure_eq_emp hp_bnd, emp_sepConj, hsc_s, hrc_n, hppk_n, hpkp_n]
  have hreg_out := ptsToU32_regIds_eq (p + 0x150#64) bobSd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_out ⊢; rw [hreg_out]
  have hv1 := pack_rustVecU8_exact (block := block) (hdrPtr := p) (bufPtr := o1)
    (by omega) h1_lo h1_63 ho1_ne ho1_bnd
  have hv2 := pack_rustVecU8_exact (block := block) (hdrPtr := p + 0x18#64) (bufPtr := o2)
    (by bv_omega) h2_lo h2_63 ho2_ne ho2_bnd
  have hv3 := pack_rustVecU8_exact (block := block) (hdrPtr := p + 0x30#64) (bufPtr := o3)
    (by bv_omega) h3_lo h3_63 ho3_ne ho3_bnd
  have hrc := pack_vecProtoChain_nil (block := block) (hdrPtr := p + 0x48#64) (by bv_omega)
  have hv4 := pack_rustVecU8_exact (block := block) (hdrPtr := p + 0x60#64) (bufPtr := o4)
    (by bv_omega) h4_lo h4_63 ho4_ne ho4_bnd
  have hv5 := pack_rustVecU8_exact (block := block) (hdrPtr := p + 0x78#64) (bufPtr := o5)
    (by bv_omega) h5_lo h5_63 ho5_ne ho5_bnd
  have hsc := sepImp_mp_swap (ptsTo (p + 0x90#64) .full bsSc) (ProtoChainOwn block (p + 0x90#64) .full sc)
  have hppk := pack_optPendingPreKey_none (block := block) (p := p + 0xf8#64)
    (w8 := wPpk8) (w16 := -1#64) (w24 := wPpk24) (w28 := wPpk28) (w32 := wPpk32)
    (w40 := wPpk40) (pad4 := pPpk) (by bv_omega) huPpk
  have hpkp := pack_optPendingKyber_none (block := block) (p := p + 0x128#64)
    (w8 := wPkp8) (w16 := -1#64) (w24 := wPkp24) (pad4 := pPkp) (by bv_omega) huPkp
  dsimp only [ptsToU64, ptsToU32, ptsToU128, vecNoneNicheWord, OptProtoChainOwn]
    at hv1 hv2 hv3 hrc hv4 hv5 hsc hppk hpkp ⊢
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hrc hv4 hv5 hsc hppk hpkp ⊢
  sep_rw [hv1, hv2, hv3, hrc, hv4, hv5, hsc, hppk, hpkp]; sep_perm

/-- Shared repacker for an unpacked original `SessionRecordRawOwn` (used by
both `Bug33DecryptPrekey4` and `WeakStateDecryptPrekey3a`). -/
theorem mdp_repack_rec {block : BitVec 64 → Nat → SepProp}
    {p b1 b2 b3 bRc b4 b5 : BitVec 64} {c1 c2 c3 cRc c4 c5 : Nat}
    {prev : List (List (BitVec 8))} {ppkT40 pkpT24 : List (BitVec 8)}
    {sc : ProtoChainData} {bobSd : ProtoSessionData}
    (hrec_bnd : p.toNat + 368 ≤ 2 ^ 64)
    (hsc_s : bobSd.senderChain = some sc) (hrc_n : bobSd.receiverChains = [])
    (hppk_n : bobSd.pendingPreKey = none) (hpkp_n : bobSd.pendingKyberPreKey = none)
    (h1_le : bobSd.localIdentityPublic.length ≤ c1) (h1_63 : c1 < 2 ^ 63)
    (hb1_ne : b1 ≠ 0#64) (hb1_bnd : b1.toNat + c1 ≤ 2 ^ 64) (hc1_nz : c1 ≠ 0)
    (h2_le : bobSd.remoteIdentityPublic.length ≤ c2) (h2_63 : c2 < 2 ^ 63)
    (hb2_ne : b2 ≠ 0#64) (hb2_bnd : b2.toNat + c2 ≤ 2 ^ 64) (hc2_nz : c2 ≠ 0)
    (h3_le : bobSd.rootKey.length ≤ c3) (h3_63 : c3 < 2 ^ 63)
    (hb3_ne : b3 ≠ 0#64) (hb3_bnd : b3.toNat + c3 ≤ 2 ^ 64) (hc3_nz : c3 ≠ 0)
    (hRc_le : 0 ≤ cRc) (hRc_63 : cRc < 2 ^ 63) (hRc_104 : 104 * cRc < 2 ^ 63)
    (hbRc_ne : bRc ≠ 0#64) (hbRc_al : bRc.toNat % 8 = 0) (hbRc_bnd : bRc.toNat + 104 * cRc ≤ 2 ^ 64)
    (h4_le : bobSd.aliceBaseKey.length ≤ c4) (h4_63 : c4 < 2 ^ 63)
    (hb4_ne : b4 ≠ 0#64) (hb4_bnd : b4.toNat + c4 ≤ 2 ^ 64) (hc4_nz : c4 ≠ 0)
    (h5_le : bobSd.pqRatchetState.length ≤ c5) (h5_63 : c5 < 2 ^ 63)
    (hb5_ne : b5 ≠ 0#64) (hb5_bnd : b5.toNat + c5 ≤ 2 ^ 64) (hc5_nz : c5 ≠ 0)
    (hppk_40 : ppkT40.length = 40) (hpkp_24 : pkpT24.length = 24) :
    (RustVecVecU8Own block p .full prev ∗
     ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (p + 0x20#64) .full b1 ∗
     ptsToU64 (p + 0x28#64) .full (BitVec.ofNat 64 bobSd.localIdentityPublic.length) ∗
     ptsTo b1 .full bobSd.localIdentityPublic ∗
     ptsToUninit (b1 + BitVec.ofNat 64 bobSd.localIdentityPublic.length) (c1 - bobSd.localIdentityPublic.length) ∗ block b1 c1 ∗
     ptsToU64 (p + 0x30#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (p + 0x38#64) .full b2 ∗
     ptsToU64 (p + 0x40#64) .full (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length) ∗
     ptsTo b2 .full bobSd.remoteIdentityPublic ∗
     ptsToUninit (b2 + BitVec.ofNat 64 bobSd.remoteIdentityPublic.length) (c2 - bobSd.remoteIdentityPublic.length) ∗ block b2 c2 ∗
     ptsToU64 (p + 0x48#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (p + 0x50#64) .full b3 ∗
     ptsToU64 (p + 0x58#64) .full (BitVec.ofNat 64 bobSd.rootKey.length) ∗
     ptsTo b3 .full bobSd.rootKey ∗
     ptsToUninit (b3 + BitVec.ofNat 64 bobSd.rootKey.length) (c3 - bobSd.rootKey.length) ∗ block b3 c3 ∗
     ptsToU64 (p + 0x60#64) .full (BitVec.ofNat 64 cRc) ∗ ptsToU64 (p + 0x68#64) .full bRc ∗
     ptsToU64 (p + 0x70#64) .full 0#64 ∗
     (if cRc = 0 then emp else
       ProtoChainSliceOwn block bRc .full [] ∗ ptsToUninit (bRc + 0#64) (104 * (cRc - 0)) ∗ block bRc (104 * cRc)) ∗
     ptsToU64 (p + 0x78#64) .full (BitVec.ofNat 64 c4) ∗ ptsToU64 (p + 0x80#64) .full b4 ∗
     ptsToU64 (p + 0x88#64) .full (BitVec.ofNat 64 bobSd.aliceBaseKey.length) ∗
     ptsTo b4 .full bobSd.aliceBaseKey ∗
     ptsToUninit (b4 + BitVec.ofNat 64 bobSd.aliceBaseKey.length) (c4 - bobSd.aliceBaseKey.length) ∗ block b4 c4 ∗
     ptsToU64 (p + 0x90#64) .full (BitVec.ofNat 64 c5) ∗ ptsToU64 (p + 0x98#64) .full b5 ∗
     ptsToU64 (p + 0xa0#64) .full (BitVec.ofNat 64 bobSd.pqRatchetState.length) ∗
     ptsTo b5 .full bobSd.pqRatchetState ∗
     ptsToUninit (b5 + BitVec.ofNat 64 bobSd.pqRatchetState.length) (c5 - bobSd.pqRatchetState.length) ∗ block b5 c5 ∗
     ProtoChainOwn block (p + 0xa8#64) .full sc ∗
     ptsToU64 (p + 0x110#64) .full (-1#64) ∗ ptsTo (p + 0x118#64) .full ppkT40 ∗
     ptsToU64 (p + 0x140#64) .full (-1#64) ∗ ptsTo (p + 0x148#64) .full pkpT24 ∗
     ptsToU32 (p + 0x160#64) .full bobSd.sessionVersion ∗
     ptsToU32 (p + 0x164#64) .full bobSd.previousCounter ∗
     ptsToU64 (p + 0x168#64) .full (regIdWord bobSd)) ⊢
    SessionRecordRawOwn block p .full prev (some bobSd) := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  rw [pure_eq_emp hrec_bnd, emp_sepConj, pure_eq_emp (by bv_omega), hsc_s, hrc_n, hppk_n, hpkp_n]
  simp only [emp_sepConj, OptProtoChainOwn]
  have hrg := ptsToU32_regIds_eq ((p + 0x18#64) + 0x150#64) bobSd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrg ⊢; rw [hrg]
  have hr1 := pack_rustVecU8_orig (block := block) (hdrPtr := p + 0x18#64) (by bv_omega) h1_le h1_63 hb1_ne hb1_bnd hc1_nz
  have hr2 := pack_rustVecU8_orig (block := block) (hdrPtr := (p + 0x18#64) + 0x18#64) (by bv_omega) h2_le h2_63 hb2_ne hb2_bnd hc2_nz
  have hr3 := pack_rustVecU8_orig (block := block) (hdrPtr := (p + 0x18#64) + 0x30#64) (by bv_omega) h3_le h3_63 hb3_ne hb3_bnd hc3_nz
  have hrRc := pack_vecProtoChain_nil_orig (block := block) (hdrPtr := (p + 0x18#64) + 0x48#64) (by bv_omega)
    hRc_le hRc_63 hRc_104 hbRc_ne hbRc_al hbRc_bnd
  have hr4 := pack_rustVecU8_orig (block := block) (hdrPtr := (p + 0x18#64) + 0x60#64) (by bv_omega) h4_le h4_63 hb4_ne hb4_bnd hc4_nz
  have hr5 := pack_rustVecU8_orig (block := block) (hdrPtr := (p + 0x18#64) + 0x78#64) (by bv_omega) h5_le h5_63 hb5_ne hb5_bnd hc5_nz
  have hrPpk := pack_optPendingPreKey_none_orig (block := block) (p := (p + 0x18#64) + 0xf8#64) (by bv_omega) hppk_40
  have hrPkp := pack_optPendingKyber_none_orig (block := block) (p := (p + 0x18#64) + 0x128#64) (by bv_omega) hpkp_24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr1 hr2 hr3 hrRc hr4 hr5 hrPpk hrPkp ⊢
  sep_rw [hr1, hr2, hr3, hrRc, hr4, hr5, hrPpk, hrPkp]; sep_perm

/-- Shared repacker for an unpacked `PreKeySignalMessageOwn`. -/
theorem mdp_repack_pm {block : BitVec 64 → Nat → SepProp}
    {ctPtr : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {pad7Sm pad7Pm : List (BitVec 8)}
    (hsm_bnd : ctPtr.toNat + 120 ≤ 2 ^ 64) (hpad7Sm : pad7Sm.length = 7)
    (hct_248 : ctPtr.toNat + 248 ≤ 2 ^ 64) (hpad7Pm : pad7Pm.length = 7) :
    (RustVecU8Own block ctPtr dqCt pm.message.pqRatchet ∗
     RustBoxSliceOwn block (ctPtr + 0x18#64) dqCt pm.message.ciphertext ∗
     RustBoxSliceOwn block (ctPtr + 0x28#64) dqCt pm.message.serialized ∗
     PublicKeyAt (ctPtr + 0x38#64) dqCt pm.message.senderRatchetKey ∗
     OptBoxSliceOwn block (ctPtr + 0x58#64) dqCt innerAddrs ∗
     ptsToU32 (ctPtr + 0x68#64) dqCt pm.message.counter ∗
     ptsToU32 (ctPtr + 0x6c#64) dqCt pm.message.previousCounter ∗
     ptsToU8 (ctPtr + 0x70#64) dqCt pm.message.messageVersion ∗ ptsTo (ctPtr + 0x71#64) dqCt pad7Sm ∗
     OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
     RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
     OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
     PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
     ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗ ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
     ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗ ptsTo (ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs := by
  unfold PreKeySignalMessageOwn
  have hsm : (RustVecU8Own block ctPtr dqCt pm.message.pqRatchet ∗
      RustBoxSliceOwn block (ctPtr + 0x18#64) dqCt pm.message.ciphertext ∗
      RustBoxSliceOwn block (ctPtr + 0x28#64) dqCt pm.message.serialized ∗
      PublicKeyAt (ctPtr + 0x38#64) dqCt pm.message.senderRatchetKey ∗
      OptBoxSliceOwn block (ctPtr + 0x58#64) dqCt innerAddrs ∗
      ptsToU32 (ctPtr + 0x68#64) dqCt pm.message.counter ∗
      ptsToU32 (ctPtr + 0x6c#64) dqCt pm.message.previousCounter ∗
      ptsToU8 (ctPtr + 0x70#64) dqCt pm.message.messageVersion ∗ ptsTo (ctPtr + 0x71#64) dqCt pad7Sm) ⊢
      SignalMessageOwn block ctPtr dqCt pm.message innerAddrs := by
    unfold SignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Sm)
    rw [pure_eq_emp ⟨hsm_bnd, hpad7Sm⟩, emp_sepConj]; exact Entails.rfl
  refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
  rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; sep_rw [hsm]; sep_perm

theorem mdp_vec_clone_budget (n1 n2 n3 n4 n5 : Nat)
    (h1 : n1 ≤ 4096) (h2 : n2 ≤ 4096) (h3 : n3 ≤ 4096) (h4 : n4 ≤ 4096) (h5 : n5 ≤ 262144) :
    mallocPhysCost n1 + mallocPhysCost n2 + mallocPhysCost n3 +
      mallocPhysCost n4 + mallocPhysCost n5 ≤ 6000000 ∧
    mallocSlotsCost n1 + mallocSlotsCost n2 + mallocSlotsCost n3 +
      mallocSlotsCost n4 + mallocSlotsCost n5 ≤ 320 := by
  have _ := mallocPhysCost_le_linear n1; have _ := mallocPhysCost_le_linear n2
  have _ := mallocPhysCost_le_linear n3; have _ := mallocPhysCost_le_linear n4
  have _ := mallocPhysCost_le_linear n5
  have _ := mallocSlotsCost_le_const n1; have _ := mallocSlotsCost_le_const n2
  have _ := mallocSlotsCost_le_const n3; have _ := mallocSlotsCost_le_const n4
  have _ := mallocSlotsCost_le_const n5; omega

theorem mdp_chain_clone_budget (sc : ProtoChainData)
    (h1 : sc.senderRatchetKey.length ≤ 64) (h2 : sc.senderRatchetKeyPrivate.length ≤ 64)
    (h3 : ∀ ck, sc.chainKey = some ck → ck.key.length ≤ 64) (h4 : sc.messageKeys = []) :
    ProtoChainCloneBounded sc ∧
    SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ 4000000 ∧
    SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ 320 := by
  have hmax : ∀ n, n ≤ 64 → n ≤ MAX_MALLOC_REQ := fun n hn => by dsimp [MAX_MALLOC_REQ]; omega
  have _ := mallocPhysCost_le_linear sc.senderRatchetKey.length
  have _ := mallocPhysCost_le_linear sc.senderRatchetKeyPrivate.length
  have _ := mallocSlotsCost_le_const sc.senderRatchetKey.length
  have _ := mallocSlotsCost_le_const sc.senderRatchetKeyPrivate.length
  refine ⟨⟨hmax _ h1, hmax _ h2,
    by cases hck : sc.chainKey with | none => trivial | some ck => exact hmax _ (h3 ck hck),
    by rw [h4]; decide, fun mk hmk => by rw [h4] at hmk; cases hmk⟩, ?_, ?_⟩
  · unfold amortizedProtoChainClonePhys LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyClonePhysCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkClonePhys
    rw [h4, show SMALL_POOL_ENTRY_PHYS = 295168 from rfl]
    cases hck : sc.chainKey with
    | none => simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
    | some ck =>
      have _ := h3 ck hck; have _ := mallocPhysCost_le_linear ck.key.length
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost]
      simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
  · unfold amortizedProtoChainCloneSlots LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyCloneSlotsCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkCloneSlots
    rw [h4, show SMALL_POOL_ENTRY_SLOTS = 112 from rfl]
    cases hck : sc.chainKey with
    | none => simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
    | some ck =>
      have _ := h3 ck hck; have _ := mallocSlotsCost_le_const ck.key.length
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost]
      simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega

theorem mdp_vecU8_peek_word0 {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {bs : List (BitVec 8)} :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ w0 : BitVec 64, ⌜(w0 + 1#64 == 0#64) = false⌝ ∗
        ptsToU64 p .full w0 ∗ (ptsToU64 p .full w0 -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun h => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine pure_sepConj_intro_left (ofNat64_add_one_ne_zero h.2.2.1) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  exact Entails.trans (by sep_perm) (pure_sepConj_intro_left h Entails.rfl)

theorem mdp_protoChain_peek_word0 {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {sc : ProtoChainData} :
    ProtoChainOwn block p .full sc ⊢
      ∃ₛ w0 : BitVec 64, ⌜(w0 + 1#64 == 0#64) = false⌝ ∗
        ptsToU64 p .full w0 ∗ (ptsToU64 p .full w0 -∗ ProtoChainOwn block p .full sc) := by
  unfold ProtoChainOwn; refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (sepConj_mono_left _ mdp_vecU8_peek_word0) ?_
  rw [sepConj_comm, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun w0 => Entails.trans ?_ (sepExists_intro _ w0)
  rw [sepConj_comm, sepConj_assoc]
  refine pure_sepConj_elim_left fun hne => pure_sepConj_intro_left hne ?_
  rw [sepConj_assoc]
  refine sepConj_mono_right _ (sepImp_intro (pure_sepConj_intro_left hp ?_))
  exact Entails.trans (by sep_perm)
    (sepConj_mono_left _ (sepImp_mp_swap (ptsToU64 p .full w0)
      (RustVecU8Own block p .full sc.senderRatchetKey)))

theorem mdp_stackArgs_split (sp : BitVec 64) (dq : Dfrac) (w0 w1 w2 w3 w4 : BitVec 64) :
    ptsTo sp dq (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4) =
      (ptsTo sp dq (leBytes64 w0 ++ leBytes64 w1) ∗
       ptsTo (sp + 16#64) dq (leBytes64 w2 ++ leBytes64 w3) ∗
       ptsToU64 (sp + 32#64) dq w4) := by
  have ha1 := ptsTo_append (addr := sp) (dq := dq)
    (bs1 := leBytes64 w0 ++ leBytes64 w1)
    (bs2 := (leBytes64 w2 ++ leBytes64 w3) ++ leBytes64 w4) (by simp)
  have ha2 := ptsTo_append (addr := sp + 16#64) (dq := dq)
    (bs1 := leBytes64 w2 ++ leBytes64 w3) (bs2 := leBytes64 w4) (by simp)
  dsimp only [ptsToU64]; simp only [List.append_assoc] at ha1 ha2 ⊢
  rw [show (leBytes64 w0 ++ leBytes64 w1).length = 16 from rfl,
    show sp + BitVec.ofNat 64 16 = sp + 16#64 from rfl] at ha1
  rw [show (leBytes64 w2 ++ leBytes64 w3).length = 16 from rfl,
    show (sp + 16#64) + BitVec.ofNat 64 16 = sp + 32#64 by bv_omega] at ha2
  rw [ha1, ha2]

theorem mdp_pack_recipientParams (block : BitVec 64 → Nat → SepProp)
    (base ctPtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (selfSess : Bool) (pad6 : List (BitVec 8))
    (hbase_lt : base.toNat + 0x130 ≤ 2 ^ 64) (hl6 : pad6.length = 6) :
    (ptsTo base .full ourIk.publicKey.bytes.toList ∗
     ptsTo (base + 0x20#64) .full ourIdSk.bytes.toList ∗
     ptsTo (base + 0x40#64) .full ourSpkKp.publicKey.bytes.toList ∗
     ptsTo (base + 0x60#64) .full ourSpkKp.privateKey.bytes.toList ∗
     ptsTo (base + 0x80#64) .full theirIk.publicKey.bytes.toList ∗
     ptsTo (base + 0xa0#64) .full theirEk.bytes.toList ∗
     KemKeyPairOwn block (base + 0xc0#64) .full kpkPub kpkSec ∗
     ptsToU64 (base + 0xe0#64) .full (ctPtr + 0x90#64) ∗
     OptKeyPairAt (base + 0xe8#64) .full ourOpkKp ∗
     ptsTo (base + 0x129#64) .full
       [BitVec.truncate 8 (if selfSess then 1#64 else 0#64)] ∗
     ptsTo (base + 0x12a#64) .full pad6) ⊢
    RecipientParamsOwn block base (ctPtr + 0x90#64) .full
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
  have hsb : BitVec.truncate 8 (if selfSess then 1#64 else 0#64) =
      if selfSess then 1#8 else 0#8 := by cases selfSess <;> rfl
  rw [hsb]; unfold RecipientParamsOwn
  refine Entails.trans ?_ (sepExists_intro _ pad6)
  dsimp only [IdentityKeyPairAt, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt, ptsToU8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat rw [pure_eq_emp (by first | exact ⟨by bv_omega, hl6⟩ | bv_omega)]
  simp only [emp_sepConj]; sep_perm

theorem mdp_pksm_pko_lens (block : BitVec 64 → Nat → SepProp)
    (ctPtr : BitVec 64) (dqCt : Dfrac) (pm : PreKeySignalMessage)
    (kp : KyberPayload) (innerAddrs : Option (List (BitVec 8)))
    (hkp : pm.kyberPayload = some kp) :
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs ⊢
      ∃ₛ (kpCtPtr : BitVec 64), ⌜kpCtPtr ≠ 0#64⌝ ∗
        OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ((OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
          ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
          ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
          ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
          ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId) -∗
          PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs) := by
  unfold PreKeySignalMessageOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨h248, hl7⟩ => ?_
  rw [hkp]
  refine Entails.trans (by sep_frame; try exact Entails.rfl :
    _ ⊢ OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt (some kp) ∗ _) ?_
  dsimp only [OptKyberPayloadOwn]
  refine sepExists_mul_elim fun pad4 => pure_mul_elim fun ⟨h24, hl4⟩ => ?_
  sep_rw [rustBoxSlice_ptr_lens block (ctPtr + 0x90#64) dqCt kp.ciphertext]
  refine sepExists_mul_elim fun kpCtPtr => pure_mul_elim fun hne => ?_
  refine Entails.trans ?_ (sepExists_intro _ kpCtPtr)
  rw [pure_eq_emp hne, emp_sepConj,
    show (ctPtr + 0x90#64) + 16#64 = ctPtr + 0xa0#64 by bv_omega]
  let Rest :=
    SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
    RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
    (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr -∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ∗
    ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
    PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
    IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
    ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
    ptsTo (ctPtr + 0xf1#64) dqCt pad7
  refine Entails.trans (by dsimp only [Rest]; sep_perm :
      _ ⊢ OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗ Rest)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
  dsimp only [Rest]
  sep_rw [sepImp_mp_swap (ptsToU64 (ctPtr + 0x90#64) dqCt kpCtPtr)
    (RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext)]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h248, hl7⟩, emp_sepConj]
  have hpk_kp : (ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
      ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4 ∗
      RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext) ⊢
      ∃ₛ pad4' : List (BitVec 8), ⌜(ctPtr + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ pad4'.length = 4⌝ ∗
        RustBoxSliceOwn block (ctPtr + 0x90#64) dqCt kp.ciphertext ∗
        ptsToU32 (ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
        ptsTo ((ctPtr + 0x90#64) + 20#64) dqCt pad4' := by
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; sep_perm
  sep_rw [hpk_kp]; sep_perm

theorem mdp_repack_cliAddr {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (h32 : p.toNat + 32 ≤ 2 ^ 64) (hl7 : pad7.length = 7) :
    (RustVecU8Own block p dq name ∗ ptsToU8 (p + 24#64) dq dev ∗
     ptsTo (p + 25#64) dq pad7) ⊢ CliAddressOwn block p dq name dev := by
  unfold CliAddressOwn; refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h32, hl7⟩, emp_sepConj]; exact Entails.rfl

theorem mdp_cliAddr_ref_in {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {name : List (BitVec 8)} {dev : BitVec 8}
    (h32 : p.toNat + 32 ≤ 2 ^ 64) :
    (RustVecU8Own block p dq name ∗ ptsToU8 (p + 24#64) dq dev) ⊢
      CliAddressRef block p dq name dev := by
  unfold CliAddressRef; rw [pure_eq_emp h32, emp_sepConj]; exact Entails.rfl

theorem mdp_repack_pm_top {block : BitVec 64 → Nat → SepProp}
    {ctPtr : BitVec 64} {dqCt : Dfrac} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {pad7Pm : List (BitVec 8)}
    (hct_248 : ctPtr.toNat + 248 ≤ 2 ^ 64) (hpad7Pm : pad7Pm.length = 7) :
    (SignalMessageOwn block ctPtr dqCt pm.message innerAddrs ∗
     OptPreKeyIdAt (ctPtr + 0x78#64) dqCt pm.preKeyId ∗
     RustBoxSliceOwn block (ctPtr + 0x80#64) dqCt pm.serialized ∗
     OptKyberPayloadOwn block (ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
     PublicKeyAt (ctPtr + 0xa8#64) dqCt pm.baseKey ∗
     IdentityKeyAt (ctPtr + 0xc8#64) dqCt pm.identityKey ∗
     ptsToU32 (ctPtr + 0xe8#64) dqCt pm.registrationId ∗
     ptsToU32 (ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
     ptsToU8 (ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
     ptsTo (ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
    PreKeySignalMessageOwn block ctPtr dqCt pm innerAddrs := by
  unfold PreKeySignalMessageOwn; refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
  rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl

theorem mdp_repack_optKp {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {dq : Dfrac} {kp : KyberPayload} {pad4 : List (BitVec 8)}
    (h24 : p.toNat + 24 ≤ 2 ^ 64) (hl4 : pad4.length = 4) :
    (RustBoxSliceOwn block p dq kp.ciphertext ∗
     ptsToU32 (p + 16#64) dq kp.preKeyId ∗ ptsTo (p + 20#64) dq pad4) ⊢
    OptKyberPayloadOwn block p dq (some kp) := by
  unfold OptKyberPayloadOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨h24, hl4⟩, emp_sepConj]; exact Entails.rfl

theorem mdp_fold_savedRegs (rb0 : MachineRegs) :
    (ptsTo (rb0.sp - 112#64) .full
       (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
     ptsTo ((rb0.sp - 112#64) + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
     ptsTo ((rb0.sp - 112#64) + 32#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
     ptsTo ((rb0.sp - 112#64) + 48#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
     ptsTo ((rb0.sp - 112#64) + 64#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
     ptsTo ((rb0.sp - 112#64) + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
     ptsTo ((rb0.sp - 112#64) + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    MdpSavedRegs (rb0.sp - 0x70#64) rb0 := by
  rw [show rb0.sp - 112#64 = rb0.sp - 0x70#64 from rfl]
  dsimp only [MdpSavedRegs]; sep_perm

theorem mdp_fold_args70 (pl : LinkPlacement) (a : MdpFrontArgs) :
    (ptsTo (a.futPtr + 0x70#64) .full (leBytes64 a.ctPtr ++ leBytes64 a.remoteAddrPtr ++
       (leBytes64 a.localAddrPtr ++ leBytes64 a.sessionStorePtr)) ∗
     ptsTo (a.futPtr + 0x90#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++
       leBytes64 a.identityStorePtr ++
       (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 a.preKeyStorePtr)) ∗
     ptsTo (a.futPtr + 0xb0#64) .full (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
       leBytes64 a.signedPreKeyStorePtr ++
       (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 a.kyberPreKeyStorePtr)) ∗
     ptsTo (a.futPtr + 0xd0#64) .full
       (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 a.csprngPtr)) ⊢
    MdpArgsBlock pl (a.futPtr + 0x70#64) a := by
  rw [ptsTo_quad64_split (a.futPtr + 0x70#64), ptsTo_quad64_split (a.futPtr + 0x90#64),
    ptsTo_quad64_split (a.futPtr + 0xb0#64), mdp_ptsTo_pair64_split (a.futPtr + 0xd0#64)]
  dsimp only [MdpArgsBlock]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem mdp_join_u8_tail39 (p : BitVec 64) (b : BitVec 8) {t : List (BitVec 8)} (hl : t.length = 39) :
    (ptsToU8 (p + 8#64) .full b ∗ ptsTo (p + 9#64) .full t) = ptsTo (p + 8#64) .full (b :: t) := by
  dsimp only [ptsToU8]
  have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b]) (bs2 := t) (by simp [hl])
  rw [List.singleton_append, show BitVec.ofNat 64 ([b] : List (BitVec 8)).length = 1#64 from rfl,
    show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at h
  exact h.symm

/-! ## 7. Shared Stage A/B Packers, Budgets, and Tail Helpers -/

theorem mdp_split_ptsTo_336 {bs336 : List (BitVec 8)} (hl336 : bs336.length = 336)
    (p : BitVec 64) : ptsTo p .full bs336 =
      (ptsToU64 p .full (word64OfBytesLE bs336 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗
       ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗
       ptsToU64 (p + 40#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗
       ptsTo (p + 48#64) .full (bs336.drop 48)) := by
  rw [split_ptsTo_word64 p (n := 328) hl336,
    split_ptsTo_word64 (p + 8#64) (n := 320) (by simp [hl336]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 312) (by simp [hl336]),
    split_ptsTo_word64 (((p + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]),
    split_ptsTo_word64 ((((p + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]),
    split_ptsTo_word64 (((((p + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288)
      (by simp [hl336])]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem mdp_repack_curveKp_ok {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {kp : KeyPair} {pad7 : List (BitVec 8)}
    (h72 : p.toNat + 72 ≤ 2 ^ 64) (hl7 : pad7.length = 7) :
    (ptsToU8 p .full 0#8 ∗ KeyPairAt (p + 1#64) .full kp ∗ ptsTo (p + 65#64) .full pad7) ⊢
      CurveKeyPairSerdeResultOwn block p .full (.ok kp) := by
  unfold CurveKeyPairSerdeResultOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨h72, hl7⟩, emp_sepConj]; exact Entails.rfl

theorem mdp_kem_heap_after_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pub priv kpkPub kpkSec : List (BitVec 8)} {pa sa : Nat}
    (hkem : kemKeyPairOpt pub priv = some (kpkPub, kpkSec)) :
    kemKeyPairHeapAfter m pub priv pa sa =
      m.Heap (pa - mallocPhysCost 1568 - mallocPhysCost 3168)
        (sa - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
  unfold kemKeyPairOpt at hkem; split at hkem
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  · cases hkem

theorem mdp_pack_kem {block : BitVec 64 → Nat → SepProp}
    {p ekPtr dkPtr : BitVec 64} {kpkPub kpkSec : List (BitVec 8)}
    (hp32 : p.toNat + 32 ≤ 2 ^ 64)
    (hek1568 : kpkPub.length = 1568) (hdk3168 : kpkSec.length = 3168)
    (hek_63 : kpkPub.length < 2 ^ 63) (hek_ne : ekPtr ≠ 0#64)
    (hek_bnd : ekPtr.toNat + kpkPub.length ≤ 2 ^ 64)
    (hdk_63 : kpkSec.length < 2 ^ 63) (hdk_ne : dkPtr ≠ 0#64)
    (hdk_bnd : dkPtr.toNat + kpkSec.length ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 ekPtr) ∗
     ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 1568)) ∗
     ptsTo ekPtr .full kpkPub ∗ block ekPtr 1568 ∗
     ptsTo (p + 16#64) .full (leBytes64 dkPtr) ∗
     ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 3168)) ∗
     ptsTo dkPtr .full kpkSec ∗ block dkPtr 3168) ⊢
    KemKeyPairOwn block p .full kpkPub kpkSec := by
  unfold KemKeyPairOwn
  have hek :
      (ptsTo p .full (leBytes64 ekPtr) ∗
       ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 1568)) ∗
       ptsTo ekPtr .full kpkPub ∗ block ekPtr 1568) ⊢
      RustBoxSliceOwn block p .full kpkPub := by
    unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ ekPtr)
    rw [pure_eq_emp ⟨by bv_omega, hek_63, hek_ne, hek_bnd⟩, emp_sepConj]
    simp only [hek1568, show ¬(1568 = 0) by decide, ↓reduceIte]
    dsimp only [ptsToU64]; sep_perm
  have hdk :
      (ptsTo (p + 16#64) .full (leBytes64 dkPtr) ∗
       ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 3168)) ∗
       ptsTo dkPtr .full kpkSec ∗ block dkPtr 3168) ⊢
      RustBoxSliceOwn block (p + 16#64) .full kpkSec := by
    unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ dkPtr)
    rw [pure_eq_emp ⟨by bv_omega, hdk_63, hdk_ne, hdk_bnd⟩, emp_sepConj]
    simp only [hdk3168, show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [ptsToU64]; sep_perm
  rw [pure_eq_emp ⟨hp32, hek1568, hdk3168⟩, emp_sepConj]
  exact Entails.trans (by sep_perm) (sepConj_mono hek hdk)

theorem mdp_alloc21_pure {pa sa : Nat}
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa) :
    1 ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
    (BitVec.zeroExtend 64 21#32).toNat ≤ MAX_MALLOC_REQ ∧
    (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
    (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
    mallocPhysCost (BitVec.zeroExtend 64 21#32).toNat ≤ pa ∧
    mallocSlotsCost (BitVec.zeroExtend 64 21#32).toNat ≤ sa := by
  change 1 ≤ 21 ∧ 21 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 21 ∧
    mallocPhysCost 21 ≤ pa ∧ mallocSlotsCost 21 ≤ sa
  dsimp [MAX_MALLOC_REQ]; exact ⟨by omega, by omega, by omega, by omega, hpa21, hsa21⟩

theorem mdp_pack_eager_spe21 {block : BitVec 64 → Nat → SepProp}
    {p bufPtr : BitVec 64} {cstBs pad15 str21 : List (BitVec 8)}
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hl15 : pad15.length = 15) (hstr21 : str21.length = 21)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + 21 ≤ 2 ^ 64)
    (hcst : cstBs = leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64) :
    (ptsTo p .full cstBs ∗
     ptsTo (p + 16#64) .full (leBytes64 bufPtr) ∗
     ptsTo (p + 24#64) .full (leBytes64 (BitVec.zeroExtend 64 21#32)) ∗
     ptsTo (p + 32#64) .full [BitVec.truncate 8 3#64] ∗
     ptsTo (p + 33#64) .full pad15 ∗
     ptsTo bufPtr .full str21 ∗ block bufPtr 21) ⊢
    SignalProtocolErrorValOwn block p .full (.withString 24 str21 (3#8 :: pad15)) := by
  rw [hcst, ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq
    p (speTagBaseWord + 24#64) 21#64]
  have ht16 : (ptsTo (p + 32#64) .full [3#8] ∗ ptsTo (p + 33#64) .full pad15) =
      ptsTo (p + 32#64) .full (3#8 :: pad15) := by
    have hp := (ptsTo_append (addr := p + 32#64) (dq := .full)
      (bs1 := [3#8]) (bs2 := pad15) (by simp [hl15])).symm
    simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc,
      BitVec.reduceAdd] using hp
  have hvec := pack_rustVecU8Own_full_exact (block := block)
    (hdrPtr := p + 8#64) (bufPtr := bufPtr) (bs := str21)
    ⟨by bv_omega, Nat.le_refl _, by rw [hstr21]; decide, hbuf_nz,
      by rw [hstr21]; exact hbuf_bnd⟩ (by rw [hstr21]; decide)
  rw [hstr21] at hvec
  dsimp only [SignalProtocolErrorValOwn]
  rw [pure_eq_emp ⟨hp48, by decide, by simp [hl15]⟩, emp_sepConj]
  dsimp only [ptsToU64] at hvec ⊢
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht16 hvec ⊢
  exact Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm)
    (sepConj_mono_right _ (sepConj_mono_left _ hvec))

theorem mdp_pack_idKeyAt {p : BitVec 64} {dq : Dfrac} {ik : IdentityKey}
    (hp32 : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p dq ik.publicKey.bytes.toList ⊢ IdentityKeyAt p dq ik := by
  dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hp32, emp_sepConj]; exact Entails.rfl

theorem mdp_pack_pubKeyAt {p : BitVec 64} {dq : Dfrac} {pk : PublicKey}
    (hp32 : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p dq pk.bytes.toList ⊢ PublicKeyAt p dq pk := by
  dsimp only [PublicKeyAt]; rw [pure_eq_emp hp32, emp_sepConj]; exact Entails.rfl

theorem mdp_pack_keyPairAt {p : BitVec 64} {dq : Dfrac} {kp : KeyPair}
    (hp64 : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p dq kp.publicKey.bytes.toList ∗ ptsTo (p + 32#64) dq kp.privateKey.bytes.toList) ⊢
      KeyPairAt p dq kp := by
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
  repeat rw [pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj]; exact Entails.rfl

theorem mdp_repack_pollReadyVec_ok {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {pt tail16 : List (BitVec 8)}
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hl16 : tail16.length = 16) :
    (ptsToU64 p .full resultOkNeg2Word ∗ RustVecU8Own block (p + 8#64) .full pt ∗
     ptsTo (p + 32#64) .full tail16) ⊢
    PollReadyVecResultOwn block p (some pt) := by
  unfold PollReadyVecResultOwn
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hp48, hl16⟩, emp_sepConj]; exact Entails.rfl

theorem mdp_vec24_tail40_w0 {vecBs24 t12 t4 : List (BitVec 8)}
    (hvec24 : vecBs24.length = 24) :
    word32OfBytesLE vecBs24 0 = word32OfBytesLE (vecBs24 ++ (t12 ++ t4)) 0 := by
  have he : leBytes32 (word32OfBytesLE vecBs24 0) =
      leBytes32 (word32OfBytesLE (vecBs24 ++ (t12 ++ t4)) 0) := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by simp; omega), List.drop_zero, List.drop_zero]
    rw [List.take_append_of_le_length (by omega)]
  simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) he

theorem mdp_vec24_tail40_pack (p : BitVec 64) {vecBs24 t12 t4 : List (BitVec 8)}
    (hvec24 : vecBs24.length = 24) (ht12 : t12.length = 12) (ht4 : t4.length = 4) :
    let tail40 := vecBs24 ++ (t12 ++ t4)
    (ptsTo p .full (leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0)) ∗
     ptsTo (p + 20#64) .full t12 ∗ ptsTo (p + 32#64) .full t4) =
    (ptsTo p .full
       (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
        leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
     ptsToU32 (p + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
  intro tail40
  have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht12, ht4]
  have h4_eq : leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0) =
      leBytes128 (word128OfBytesLE (tail40.drop 4) 0) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hvec24]),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]), List.drop_zero, List.drop_zero]
    dsimp only [tail40]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hvec24])]
  have h20_eq : leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) ++ t12 =
      leBytes128 (word128OfBytesLE (tail40.drop 20) 0) := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [hvec24]),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ht40]), List.drop_zero, List.drop_zero]
    simp [tail40, hvec24, ht12, List.drop_append_of_le_length, List.take_append,
      List.take_of_length_le]
  have h36_eq : t4 = leBytes32 (word32OfBytesLE (tail40.drop 36) 0) := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp [ht40]), List.drop_zero]
    simp [tail40, hvec24, ht12, ht4, List.drop_append, List.drop_eq_nil_of_le,
      List.take_of_length_le]
  dsimp only [ptsToU32]; rw [← h36_eq, ← h4_eq, ← h20_eq]
  have ha1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes128 (word128OfBytesLE (vecBs24.drop 4) 0))
    (bs2 := leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0) ++ t12) (by simp [ht12])
  have ha2 := ptsTo_append (addr := p + 16#64) (dq := .full)
    (bs1 := leBytes32 (word32OfBytesLE (vecBs24.drop 20) 0)) (bs2 := t12) (by simp [ht12])
  simp only [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes32_length,
    BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
  rw [ha1, ha2]; simp only [sepConj_assoc]

theorem mdp_wand_poll_vec {block : BitVec 64 → Nat → SepProp}
    {sretPtr : BitVec 64} {pt vecBs24 tail16 : List (BitVec 8)}
    (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hvec24 : vecBs24.length = 24) (ht16 : tail16.length = 16) :
    (ptsTo (sretPtr + 8#64) .full vecBs24 -∗ RustVecU8Own block (sretPtr + 8#64) .full pt) ⊢
    ((ptsToU64 sretPtr .full (-2#64) ∗ ptsTo (sretPtr + 8#64) .full (vecBs24 ++ tail16)) -∗
      PollReadyVecResultOwn block sretPtr (some pt)) := by
  refine sepImp_intro ?_
  have hsp40 := ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
    (bs1 := vecBs24) (bs2 := tail16) (by simp [hvec24, ht16])
  rw [hvec24, show (sretPtr + 8#64) + BitVec.ofNat 64 24 = sretPtr + 32#64 by bv_omega] at hsp40
  rw [hsp40]; unfold PollReadyVecResultOwn
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  rw [pure_eq_emp ⟨hsret_48, ht16⟩, emp_sepConj]; dsimp only [resultOkNeg2Word]
  sep_rw [sepImp_mp_swap (ptsTo (sretPtr + 8#64) .full vecBs24)
    (RustVecU8Own block (sretPtr + 8#64) .full pt)]
  sep_perm

theorem mdp_bhead {c r p : Nat} (h : c + r ≤ p) : c ≤ p :=
  Nat.le_trans (Nat.le_add_right c r) h

theorem mdp_bnext {c r p p' : Nat} (h : c + r ≤ p) (hs : p - c ≤ p') : r ≤ p' :=
  Nat.le_trans (Nat.le_sub_of_add_le' (Nat.add_comm c r ▸ h)) hs

theorem mdp_bsub_le {c' c p p' : Nat} (hcc : c' ≤ c) (hs : p - c' ≤ p') : p - c ≤ p' :=
  Nat.le_trans (Nat.sub_le_sub_left hcc p) hs

theorem mdp_bchain {p0 a p1 b p2 : Nat} (h1 : p0 - a ≤ p1) (h2 : p1 - b ≤ p2) :
    p0 - (a + b) ≤ p2 := by
  rw [← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_right h1 b) h2

theorem mdp_bend {a b p0 p1 : Nat} (hab : a ≤ b) (h : p0 - a ≤ p1) : p0 - b ≤ p1 :=
  Nat.le_trans (Nat.sub_le_sub_left hab p0) h

theorem mdp_bsum11 (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) :
    ((((((((((c1 + c2) + c3) + c4) + c5) + c6) + c7) + c8) + c9) + c10) + c11) =
    c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + (c8 + (c9 + (c10 + c11))))))))) := by omega

abbrev MdpCommitDirs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (dqCt dqR dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chPeers chOt chLr chSess : DirChanges) : SepProp :=
  PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
  CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
  LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (a.identityStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chPeers ∗
  LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block a.kyberPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt ∗
  LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr ∗
  LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block a.sessionStorePtr
    (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
  openatCap ∗ AtomSep.fsEntries dqFs entries

inductive MdpCommitFutSite
  | saveId
  | markKpk
  | storeSess

@[expose] def MdpCommitFutSite.vtAtom : MdpCommitFutSite → AtomSep.ObjLink.ObjDataAtom
  | .saveId => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityFutVtAtom
  | .markKpk => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.markKyberPreKeyUsedFutVtAtom
  | .storeSess => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionFutVtAtom

@[expose] def MdpCommitFutSite.pollAtom : MdpCommitFutSite → CodeAtom
  | .saveId => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.saveIdentityPollAtom
  | .markKpk => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.markKyberPreKeyUsedPollAtom
  | .storeSess => LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.storeSessionPollAtom

theorem MdpCommitFutSite.vtLoaded {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre) :
    (s : MdpCommitFutSite) →
    ctx ⊢ LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DynFutureVtableLoaded
      pl s.vtAtom s.pollAtom 32
  | .saveId => hs.vt_save_identity
  | .markKpk => hs.vt_mark_kpk
  | .storeSess => hs.vt_store_session

set_option hygiene false in
macro "mdp_fut_drop_arm" reachesFn:ident win:term:arg baseOff:term:arg locOff:term:arg
    venOff:term:arg callOff:num endOff:term:arg exitOff:term:arg
    futOff1:term:arg futOff2:term:arg dstOff:term:arg sretOff:term:arg : tactic => `(tactic| (
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine $reachesFn $win $baseOff $locOff hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven1 => ?_
  have _ := hven1 ($win).id $venOff
  sym_steps 9; mdp_bind_upd rb0 hsimd rPre hsimdPre
  mdp_fut_drop_noop pl ctx $win $baseOff rPre spF rem hspF_al
    $callOff $endOff hs.fut_drop_noop_ok rD hcsD
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPre hcsD
  sym_regs; sym_steps 4
  sym_call (liftMdpSymOk $win $baseOff
    (ptsTo_drop_future_dealloc m futPtr 32 pa sa hpl hrt hm))
  mdp_bind_call rb0 (simdV10To15Eq_upd hsimdD) rF hcsF hsimdF
  sym_steps 2; sym_bind_regs rOut
  exit_mdp_to ctx $exitOff
  sym_reclaim a.futPtr + $futOff1, 8
  sym_reclaim a.futPtr + $futOff2, 8
  sym_reclaim spF + $dstOff, 36
  sym_reclaim spF + $sretOff, 48
  apply Reaches.mono_pre
  swap
  · apply hk rOut <;> first | rfl | exact simdV10To15Eq_upd hsimdF
  · sep_cancel))

end BugInjection.Proofs.Computational.Tier1a.MdpCommon
