/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.HaclSha256UpdateDecomp
meta import ProofLib.VDec.IR.Tactics
meta import LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs
import ProofLib.ABI.FrameAuto

/-!
# Verification of `libcrux_sha2::hacl::sha256_update` (`LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate`)

Verifies the 2,074-instruction SHA-256 block-compression function
`_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_update` in `GeneratedLean.CryptoAtoms` against
`sha256CompressState` via `ProofLib.VDec` `LowIR` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded emp ptsTo ptsToU32 ptsToU64 ptsToUninit Entails sepConj sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.HMAC (ShaState)
open LibsignalBinary.Generated.Crypto (rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (
  sha256CompressState sha256CompressState_toList)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes ptsTo_shaStateBytes_eq_cells32)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs (
  sha256W sha256T1 sha256T2 sha256A sha256E sha256A_0 sha256A_1 sha256A_2 sha256A_3
  sha256E_0 sha256E_1 sha256E_2 sha256E_3 sha256CompressBlock_eq_sha256AE
  sha256W_init_off haclW_step1 haclW_step2 haclW_step3
  haclT1_eq1 haclT1_eq2 haclT1_eq3 haclT1_eq4 haclT2_eq1 haclT2_eq2
  sha256E_from_t1 sha256A_from_t1_t2' sha256Final4
  haclFinal0 haclFinal1 haclFinal2 haclFinal3 haclFinal4 haclFinal5 haclFinal6 haclFinal7
  trunc32_zext64)

/-- Mangled symbol name for `libcrux_sha2::hacl::sha256_update`. -/
@[expose] def haclSha256UpdateSym : String :=
  "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_update"

/-- `AbiSpec` for `libcrux_sha2::hacl::sha256_update(block: &[u8], hash: &mut [u32])`:
compresses `bs.take 64` (`64 ≤ bs.length`) into the 8-word little-endian state `st` at `stA`
(`8 ≤ rb.x3.toNat`), using 160 bytes of stack. -/
@[expose] def haclSha256UpdateSpec (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : AbiSpec where
  stackNeed := 160
  pre := fun rb =>
    ⌜rb.x0 = blkA ∧ rb.x1.toNat = bs.length ∧ 64 ≤ bs.length ∧
      blkA.toNat + bs.length ≤ 2 ^ 64 ∧
      rb.x2 = stA ∧ 8 ≤ rb.x3.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo blkA dqBlk bs ∗
    ptsTo stA .full (shaStateBytes st)
  post := fun _ _ =>
    ptsTo blkA dqBlk bs ∗
    ptsTo stA .full (shaStateBytes (sha256CompressState st (bs.take 64)))

#derive_abi_frames haclSha256UpdateSpec

/-! ## 1. `LowIR` Memory-Cell & Scratch-Alloca Helpers -/

private theorem bv64_add_const_fold (x a b c : BitVec 64) (h : (a + b == c) = true) :
    (x + a) + b = x + c := by rw [BitVec.add_assoc, beq_iff_eq.mp h]
private theorem bv64_add_const_zero (x a b : BitVec 64) (h : (a + b == 0#64) = true) :
    (x + a) + b = x := by rw [BitVec.add_assoc, beq_iff_eq.mp h, BitVec.add_zero]
private theorem bv32_and_eq (a b c : BitVec 32) (h : (a &&& b == c) = true) : a &&& b = c :=
  beq_iff_eq.mp h
private theorem bv32_or_eq (a b c : BitVec 32) (h : (a ||| b == c) = true) : a ||| b = c :=
  beq_iff_eq.mp h

private theorem ptsTo_drop_split4 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (h : off + 4 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo (addr + BitVec.ofNat 64 off) dq (bs.drop off) =
      (ptsToU32 (addr + BitVec.ofNat 64 off) dq (word32OfBytesLE bs off) ∗
       ptsTo (addr + BitVec.ofNat 64 (off + 4)) dq (bs.drop (off + 4))) := by
  have htake : (bs.drop off).take 4 ++ bs.drop (off + 4) = bs.drop off := by
    rw [show bs.drop (off + 4) = (bs.drop off).drop 4 by rw [List.drop_drop, Nat.add_comm]]
    exact List.take_append_drop 4 (bs.drop off)
  have htlen : ((bs.drop off).take 4).length = 4 := by rw [List.length_take, List.length_drop]; omega
  conv_lhs => rw [← htake]
  rw [AtomSep.ptsTo_append (by rw [htlen, List.length_drop]; omega), htlen,
      ← AtomSep.Pure.leBytes32_word32OfBytesLE h, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem ptsTo_block64_eq_cells32 (a : BitVec 64) (dq : Dfrac) (b : List (BitVec 8))
    (hlen : b.length = 64) :
    ptsTo a dq b =
      (ptsToU32 a dq (word32OfBytesLE b 0) ∗ ptsToU32 (a + 4#64) dq (word32OfBytesLE b 4) ∗
       ptsToU32 (a + 8#64) dq (word32OfBytesLE b 8) ∗ ptsToU32 (a + 12#64) dq (word32OfBytesLE b 12) ∗
       ptsToU32 (a + 16#64) dq (word32OfBytesLE b 16) ∗ ptsToU32 (a + 20#64) dq (word32OfBytesLE b 20) ∗
       ptsToU32 (a + 24#64) dq (word32OfBytesLE b 24) ∗ ptsToU32 (a + 28#64) dq (word32OfBytesLE b 28) ∗
       ptsToU32 (a + 32#64) dq (word32OfBytesLE b 32) ∗ ptsToU32 (a + 36#64) dq (word32OfBytesLE b 36) ∗
       ptsToU32 (a + 40#64) dq (word32OfBytesLE b 40) ∗ ptsToU32 (a + 44#64) dq (word32OfBytesLE b 44) ∗
       ptsToU32 (a + 48#64) dq (word32OfBytesLE b 48) ∗ ptsToU32 (a + 52#64) dq (word32OfBytesLE b 52) ∗
       ptsToU32 (a + 56#64) dq (word32OfBytesLE b 56) ∗ ptsToU32 (a + 60#64) dq (word32OfBytesLE b 60)) := by
  have h0 : ptsTo a dq b = ptsTo (a + BitVec.ofNat 64 0) dq (b.drop 0) := by simp [BitVec.add_zero]
  rw [h0]; iterate 16 (rw [ptsTo_drop_split4 a dq b _ (by omega) (by omega)])
  rw [show b.drop 64 = [] by rw [List.drop_eq_nil_iff]; omega,
      AtomSep.ptsTo_nil, AtomSep.sepConj_emp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem uninit56_split (p : BitVec 64) :
    ptsToUninit p 56 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 4 ∗ ptsToUninit (p + 20#64) 4 ∗ ptsToUninit (p + 24#64) 4 ∗
       ptsToUninit (p + 28#64) 4 ∗ ptsToUninit (p + 32#64) 4 ∗ ptsToUninit (p + 36#64) 4 ∗
       ptsToUninit (p + 40#64) 4 ∗ ptsToUninit (p + 44#64) 4 ∗ ptsToUninit (p + 48#64) 4 ∗
       ptsToUninit (p + 52#64) 4) := by
  rw [show (56 : Nat) = 4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + 4))))))))))) from rfl]
  iterate 12 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem wpOps_store32_k {callees ab aIdx vIdx rest env P R oldV newV k}
    (hv : (VDec.IR.envGet env vIdx).as32 = newV)
    (hent : P ⊢ ptsToU32 (VDec.IR.envGet env aIdx).as64 .full oldV ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToU32 (VDec.IR.envGet env aIdx).as64 .full newV ∗ R) k) :
    VDec.IR.wpOps callees ab (.store .W32 aIdx vIdx :: rest) env P k :=
  VDec.IR.wpOps_store32 hent (by rw [hv]; exact hnext)

private theorem wpOps_store32_uninit_k {callees ab aIdx vIdx rest env P R newV k}
    (hv : (VDec.IR.envGet env vIdx).as32 = newV)
    (hent : P ⊢ ptsToUninit (VDec.IR.envGet env aIdx).as64 4 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToU32 (VDec.IR.envGet env aIdx).as64 .full newV ∗ R) k) :
    VDec.IR.wpOps callees ab (.store .W32 aIdx vIdx :: rest) env P k :=
  VDec.IR.wpOps_step ⟨R, Or.inl hent, by dsimp only [VDec.IR.encodeStoreVal]; rw [hv]; exact hnext⟩

private theorem wpOps_storePair32_uninit4 {callees ab aIdx vIdx rest env P R addr1 addr2 new1 new2 k}
    (haddr1 : (VDec.IR.envGet env aIdx).as64 = addr1) (haddr2 : addr1 + 4#64 = addr2)
    (hv1 : (VDec.IR.envGet env vIdx).as64.truncate 32 = new1)
    (hv2 : ((VDec.IR.envGet env vIdx).as64 >>> 32).truncate 32 = new2)
    (hent : P ⊢ ptsToUninit addr1 4 ∗ ptsToUninit addr2 4 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest env (ptsToU32 addr1 .full new1 ∗ ptsToU32 addr2 .full new2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.store .X64 aIdx vIdx :: rest) env P k := by
  have hle : leBytes64 (VDec.IR.envGet env vIdx).as64 = leBytes32 new1 ++ leBytes32 new2 := by
    rw [← hv1, ← hv2]; simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      ext i hi; simp only [BitVec.getElem_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      rw [decide_eq_true (by omega), Bool.true_and]; try (congr 1; omega)
  refine VDec.IR.wpOps_step ⟨R, Or.inl ?_, ?_⟩
  · dsimp only [Arm64.MemWidth.bytes]
    rw [haddr1, show (8 : Nat) = 4 + 4 from rfl, AtomSep.ptsToUninit_add (by omega), haddr2, sepConj_assoc]; exact hent
  · rw [haddr1]; dsimp only [VDec.IR.encodeStoreVal]
    rw [hle, AtomSep.ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
        AtomSep.Pure.leBytes32_length, haddr2, sepConj_assoc]; exact hnext

/-! ## 2. `LowIR` SHA-256 Meta Stepper & Folder -/

open Lean Meta Elab Tactic

private meta partial def peelLet (e : Expr) : Expr :=
  match e.cleanupAnnotations with | .letE _ _ v b _ => peelLet (b.instantiate1 v) | e => e

private meta partial def getNat? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e => if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNat? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNat? (e.getArg! 1) else none

private meta def getBvLit? (w : Nat) (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if (e.isAppOfArity ``BitVec.ofNat 2 && getNat? (e.getArg! 0) == some w) || e.isAppOfArity ``OfNat.ofNat 3 then
    (getNat? (e.getArg! 1)).map (· % (2 ^ w)) else none

private meta def getIntLit? (e : Expr) : Option Int :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Int.ofNat 1 then (getNat? e.appArg!).map Int.ofNat
  else if e.isAppOfArity ``Int.negSucc 1 then (getNat? e.appArg!).map Int.negSucc
  else if e.isAppOfArity ``OfNat.ofNat 3 then (getNat? (e.getArg! 1)).map Int.ofNat else none

private meta def mkBv (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
private meta def mkRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty e
private meta def mkTrueRefl : Expr := mkRefl (mkConst ``Bool) (mkConst ``Bool.true)
private meta def bv32Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)
private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def valTy : Expr := mkConst ``VDec.IR.Val
private meta def mkSep (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkValCons (v env : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) valTy v env
private meta def mkValNil : Expr := mkApp (mkConst ``List.nil [0]) valTy
private meta def mkZext32 (x : Expr) : Expr := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) x
private meta def mkTrunc32 (x : Expr) : Expr := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) x

private meta partial def envNth? (e : Expr) (idx : Nat) : Option Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.cons 3 then
    if idx == 0 then some (e.getArg! 1) else envNth? (e.getArg! 2) (idx - 1)
  else none

private meta partial def getNatList? (e : Expr) : Option (List Nat) :=
  let e := peelLet e
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match getNat? (e.getArg! 1), getNatList? (e.getArg! 2) with
    | some n, some rest => some (n :: rest) | _, _ => none
  else none

private meta partial def collectAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then collectAtoms (e.getArg! 1) (collectAtoms (e.getArg! 0) acc)
  else if e.isConstOf ``AtomSep.emp then acc else acc.push e

private meta def unpackI64 (v : Expr) : Expr :=
  let v := v.cleanupAnnotations
  if v.isAppOfArity ``VDec.IR.Val.i64 1 then v.appArg! else mkApp (mkConst ``VDec.IR.Val.as64) v

private meta def unpackI32Eq (v : Expr) : Expr × Expr × Option Expr :=
  let v := v.cleanupAnnotations
  if v.isAppOfArity ``VDec.IR.Val.i32 1 then (v.appArg!, v.appArg!, none)
  else if v.isAppOfArity ``VDec.IR.Val.i64 1 then
    let inner := v.appArg!.cleanupAnnotations
    if inner.isAppOfArity ``BitVec.zeroExtend 3 && getNat? (inner.getArg! 0) == some 32 then
      let x := inner.getArg! 2
      (mkTrunc32 inner, x, some (mkApp (mkConst ``trunc32_zext64) x))
    else let raw := mkApp (mkConst ``VDec.IR.Val.as32) v; (raw, raw, none)
  else let raw := mkApp (mkConst ``VDec.IR.Val.as32) v; (raw, raw, none)

private meta def optTrans (p1? p2? : Option Expr) : MetaM (Option Expr) :=
  match p1?, p2? with
  | none, x | x, none => return x
  | some p1, some p2 => return some (← mkEqTrans p1 p2)

private meta def congrBv32? (f : Expr → MetaM Expr) (h? : Option Expr) : MetaM (Option Expr) :=
  h?.mapM fun h => do mkCongrArg (← withLocalDeclD `x bv32Ty fun x => do mkLambdaFVars #[x] (← f x)) h

private meta def tryLemEq (lem : Name) (lhsTarget : Expr) : MetaM (Option (Expr × Expr)) := do
  let info ← getConstInfo lem; let lvls := info.levelParams.map fun _ => Level.zero
  let (mvars, _, body) ← forallMetaTelescopeReducing (info.instantiateTypeLevelParams lvls)
  let some (_, lhs, rhs) := body.eq? | return none
  let saved ← saveState
  if !(← withReducible (isDefEq lhs lhsTarget)) then restoreState saved; return none
  let stripOpt (e : Expr) := let e := e.cleanupAnnotations; if e.isAppOfArity ``optParam 2 then e.getArg! 0 else e
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      let mvTy := stripOpt (← instantiateMVars (← mv.mvarId!.getType))
      if let some (_, a, b) := mvTy.eq? then
        let ac := a.cleanupAnnotations; let bc := b.cleanupAnnotations
        if ac.isAppOfArity ``HSub.hSub 6 && (ac.getArg! 4).cleanupAnnotations.isMVar then
          if let (some k1, some k2) := (getNat? (ac.getArg! 5), getNat? bc) then
            (ac.getArg! 4).cleanupAnnotations.mvarId!.assign (mkNatLit (k2 + k1))
        else if ac.isAppOfArity ``HAdd.hAdd 6 && bc.isMVar then
          if let (some k1, some k2) := (getNat? (ac.getArg! 4), getNat? (ac.getArg! 5)) then
            bc.mvarId!.assign (mkNatLit (k1 + k2))
        let a' ← instantiateMVars a; let b' ← instantiateMVars b
        if ← isDefEq a' b' then mv.mvarId!.assign (← mkEqRefl (← instantiateMVars a'))
        else try mv.mvarId!.assign (← mkDecideProof (← instantiateMVars mvTy))
          catch _ => restoreState saved; return none
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      let mvTy := stripOpt (← instantiateMVars (← mv.mvarId!.getType))
      if ← isProp mvTy then
        try mv.mvarId!.assign (← mkDecideProof mvTy) catch _ => restoreState saved; return none
      else restoreState saved; return none
  return some (← instantiateMVars rhs, mkAppN (mkConst lem lvls) (← mvars.mapM instantiateMVars))

private meta def tryFoldAdd32 (a b sumE : Expr) : MetaM (Option (Expr × Expr)) := do
  let ac := a.cleanupAnnotations; let bc := b.cleanupAnnotations
  let isRot (e : Expr) (n : Nat) := let e := e.cleanupAnnotations; e.isAppOfArity ``BitVec.rotateRight 3 && getNat? (e.getArg! 2) == some n
  let cands : Array Name :=
    if ac.isAppOfArity ``sha256T1 6 then #[``sha256E_from_t1, ``haclFinal4]
    else if ac.isAppOfArity ``sha256T2 3 then #[``sha256A_from_t1_t2']
    else if ac.isAppOfArity ``sha256A 3 then #[``haclFinal0, ``haclFinal1, ``haclFinal2, ``haclFinal3]
    else if ac.isAppOfArity ``sha256E 3 then #[``haclFinal5, ``haclFinal6, ``haclFinal7]
    else if bc.isAppOfArity ``sha256T1 6 then #[``sha256Final4]
    else if ac.isAppOfArity ``HXor.hXor 6 && isRot (ac.getArg! 5) 2 then #[``haclT2_eq2]
    else if bc.isAppOfArity ``HXor.hXor 6 then
      let br := bc.getArg! 5
      if isRot br 17 then #[``haclW_step1, ``haclW_step2, ``haclW_step3]
      else if isRot br 6 then #[``haclT1_eq1, ``haclT1_eq2, ``haclT1_eq3, ``haclT1_eq4]
      else if isRot br 2 then #[``haclT2_eq1] else #[]
    else #[]
  for lem in cands do if let some res ← tryLemEq lem sumE then return some res
  return none

private meta def splitAddr (e : Expr) : Expr × Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    match getBvLit? 64 (e.getArg! 5) with | some k => (e.getArg! 4, k) | none => (e, 0)
  else (e, 0)

private meta def mkAddC64 (base : Expr) (off : Nat) : MetaM Expr :=
  if off == 0 then return base else mkAppM ``HAdd.hAdd #[base, mkBv 64 off]

private meta def unpackPackedPair? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HOr.hOr 6 then
    let l := (e.getArg! 4).cleanupAnnotations; let r := (e.getArg! 5).cleanupAnnotations
    if l.isAppOfArity ``BitVec.zeroExtend 3 && r.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
      some (l.getArg! 2, ((r.getArg! 4).cleanupAnnotations).getArg! 2) else none
  else none

private meta def finishVal (ctor : Name) (res : Expr) (h? : Option Expr) : MetaM (Expr × Expr) := do
  let v := mkApp (mkConst ctor) res
  match h? with | none => return (v, mkRefl valTy v) | some h => return (v, ← mkAppM ``congrArg #[mkConst ctor, h])

private meta def stepPureOp (callees ab po argsE rest env P k hblock : Expr) (g : MVarId) : TacticM Unit := do
  let vs := (getNatList? argsE).get!.map fun i => (envNth? env i).get!
  let po := po.cleanupAnnotations
  let un32 (ctor : Name) (f : Expr → MetaM Expr) (out? : Option (Expr × Expr) := none) : MetaM (Expr × Expr) := do
    let (_, a, ha?) := unpackI32Eq vs[0]!
    let h? ← optTrans (← congrBv32? f ha?) (out?.map Prod.snd)
    finishVal ctor (out?.map Prod.fst |>.getD (← f a)) h?
  let bin32 (f : Expr → Expr → MetaM Expr) (post? : Expr → Expr → Expr → MetaM (Option (Expr × Expr)) := fun _ _ _ => pure none) : MetaM (Expr × Expr) := do
    let (_, a, ha?) := unpackI32Eq vs[0]!; let (rawB, b, hb?) := unpackI32Eq vs[1]!
    let res ← f a b; let out? ← post? a b res
    let h12? ← optTrans (← congrBv32? (fun x => f x rawB) ha?) (← congrBv32? (f a) hb?)
    finishVal ``VDec.IR.Val.i32 (out?.map Prod.fst |>.getD res) (← optTrans h12? (out?.map Prod.snd))
  let (newVal, hv) ← match po.getAppFn.constName! with
    | ``VDec.IR.PureOp.const32 => finishVal ``VDec.IR.Val.i32 po.appArg! none
    | ``VDec.IR.PureOp.const64 => finishVal ``VDec.IR.Val.i64 po.appArg! none
    | ``VDec.IR.PureOp.allocaAddr =>
      let base := mkApp ab (po.getArg! 0); let offN := ((getIntLit? (po.getArg! 1)).getD 0 % (2 ^ 64 : Int)).toNat
      if offN == 0 then finishVal ``VDec.IR.Val.i64 base (some (← mkAppOptM ``BitVec.add_zero #[mkNatLit 64, base]))
      else finishVal ``VDec.IR.Val.i64 (← mkAddC64 base offN) none
    | ``VDec.IR.PureOp.add64 =>
      let a := unpackI64 vs[0]!; let b := unpackI64 vs[1]!
      match getBvLit? 64 b with
      | some kb =>
        let (base, ka) := splitAddr a; let kc := (ka + kb) % (2 ^ 64)
        if ka == 0 && kb == 0 then finishVal ``VDec.IR.Val.i64 base (some (← mkAppOptM ``BitVec.add_zero #[mkNatLit 64, base]))
        else if ka == 0 then finishVal ``VDec.IR.Val.i64 (← mkAddC64 base kc) none
        else if kc == 0 then finishVal ``VDec.IR.Val.i64 base (some (mkApp4 (mkConst ``bv64_add_const_zero) base (mkBv 64 ka) b mkTrueRefl))
        else finishVal ``VDec.IR.Val.i64 (← mkAddC64 base kc) (some (mkApp5 (mkConst ``bv64_add_const_fold) base (mkBv 64 ka) b (mkBv 64 kc) mkTrueRefl))
      | none => finishVal ``VDec.IR.Val.i64 (← mkAppM ``HAdd.hAdd #[a, b]) none
    | ``VDec.IR.PureOp.zext32to64 => un32 ``VDec.IR.Val.i64 (pure ∘ mkZext32)
    | ``VDec.IR.PureOp.shl64Imm => finishVal ``VDec.IR.Val.i64 (← mkAppM ``HShiftLeft.hShiftLeft #[unpackI64 vs[0]!, mkNatLit ((getNat? po.appArg!).getD 0 % 64)]) none
    | ``VDec.IR.PureOp.lsr64Imm => finishVal ``VDec.IR.Val.i64 (← mkAppM ``HShiftRight.hShiftRight #[unpackI64 vs[0]!, mkNatLit ((getNat? po.appArg!).getD 0 % 64)]) none
    | ``VDec.IR.PureOp.or64 => finishVal ``VDec.IR.Val.i64 (← mkAppM ``HOr.hOr #[unpackI64 vs[0]!, unpackI64 vs[1]!]) none
    | ``VDec.IR.PureOp.trunc64to32 =>
      let a := unpackI64 vs[0]!; let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``BitVec.zeroExtend 3 && getNat? (ac.getArg! 0) == some 32 then
        finishVal ``VDec.IR.Val.i32 (ac.getArg! 2) (some (mkApp (mkConst ``trunc32_zext64) (ac.getArg! 2)))
      else if let some (v1, v2) := unpackPackedPair? ac then
        finishVal ``VDec.IR.Val.i32 v1 (some (mkApp2 (mkConst ``VDec.IR.packPair32_lo) v1 v2))
      else if let some (v1, v2) := (if ac.isAppOfArity ``HShiftRight.hShiftRight 6 then unpackPackedPair? (ac.getArg! 4) else none) then
        finishVal ``VDec.IR.Val.i32 v2 (some (mkApp2 (mkConst ``VDec.IR.packPair32_hi) v1 v2))
      else finishVal ``VDec.IR.Val.i32 (mkTrunc32 a) none
    | ``VDec.IR.PureOp.or32 => bin32 (fun x y => mkAppM ``HOr.hOr #[x, y]) fun a b _ => do
        match getBvLit? 32 a, getBvLit? 32 b with
        | some 0, _ => return some (b, ← mkAppOptM ``BitVec.zero_or #[mkNatLit 32, b])
        | some na, some nb => let r := mkBv 32 (na ||| nb); return some (r, mkApp4 (mkConst ``bv32_or_eq) a b r mkTrueRefl)
        | _, _ => return none
    | ``VDec.IR.PureOp.and32 => bin32 (fun x y => mkAppM ``HAnd.hAnd #[x, y]) fun a b _ => do
        match getBvLit? 32 a, getBvLit? 32 b with
        | some na, some nb => let r := mkBv 32 (na &&& nb); return some (r, mkApp4 (mkConst ``bv32_and_eq) a b r mkTrueRefl)
        | _, _ => return none
    | ``VDec.IR.PureOp.xor32 => bin32 fun x y => mkAppM ``HXor.hXor #[x, y]
    | ``VDec.IR.PureOp.bic32 => bin32 fun x y => do mkAppM ``HAnd.hAnd #[x, ← mkAppM ``Complement.complement #[y]]
    | ``VDec.IR.PureOp.lsr32Imm => un32 ``VDec.IR.Val.i32 fun x => mkAppM ``HShiftRight.hShiftRight #[x, mkNatLit ((getNat? po.appArg!).getD 0 % 32)]
    | ``VDec.IR.PureOp.ror32 =>
      let n := (getBvLit? 32 (unpackI32Eq vs[1]!).2.1).getD 0 % 32
      un32 ``VDec.IR.Val.i32 fun x => pure (mkApp3 (mkConst ``BitVec.rotateRight) (mkNatLit 32) x (mkNatLit n))
    | ``VDec.IR.PureOp.extr32 =>
      let n := (getNat? po.appArg!).getD 0 % 32
      bin32 fun x y => do pure (mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 64) (mkNatLit 32)
        (← mkAppM ``HShiftRight.hShiftRight #[← mkAppM ``HAppend.hAppend #[x, y], mkNatLit n]))
    | ``VDec.IR.PureOp.rev32 =>
      let ac := (unpackI32Eq vs[0]!).2.1.cleanupAnnotations
      let blk := ac.getArg! 0; let off := (getNat? (ac.getArg! 1)).getD 0; let idx := off / 4
      let prf := mkApp6 (mkConst ``sha256W_init_off) blk (mkNatLit off) (mkNatLit idx) hblock
        (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit idx, mkNatLit 16])) (mkRefl (mkConst ``Nat) (mkNatLit off))
      un32 ``VDec.IR.Val.i32 (fun x => pure (mkTrunc32 (mkApp (mkConst ``Arm64.rev32_64) (mkZext32 x))))
        (some (mkApp2 (mkConst ``sha256W) blk (mkNatLit idx), prf))
    | ``VDec.IR.PureOp.add32 => bin32 (fun x y => mkAppM ``HAdd.hAdd #[x, y]) tryFoldAdd32
    | nm => throwError "ir_hacl: unhandled pure op {nm}"
  let next ← mkFreshExprSyntheticOpaqueMVar (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest (mkValCons newVal env) P k)
  g.assign (mkAppN (mkConst ``VDec.IR.wpOps_pure_intro_eq) #[callees, ab, po, argsE, rest, env, P, k, newVal, hv, next])
  setGoals [next.mvarId!]

private meta def pull1 (P a : Expr) : MetaM (Expr × Expr) := do
  let res ← AtomSep.pullAtomsToFront P a (dupPersistent := false)
  return (res.frameExpr, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSep a res.frameExpr) res.eqProof)

private meta def pull2 (P a1 a2 : Expr) : MetaM (Expr × Expr) := do
  let pair := mkSep a1 a2; let res ← AtomSep.pullAtomsToFront P pair (dupPersistent := false)
  let r := res.frameExpr; let rhs := mkSep a1 (mkSep a2 r)
  let eqF := mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``AtomSep.SepProp) P (mkSep pair r) rhs
    res.eqProof (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a1 a2 r)
  return (r, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhs eqF)

private meta def findAtom (atoms : Array Expr) (head : Name) (arity : Nat)
    (target : Expr) (extra? : Option Nat := none) : MetaM (Option Expr) := do
  for a in atoms do
    let ac := a.cleanupAnnotations
    if ac.isAppOfArity head arity && extra?.all (getNat? (ac.getArg! 1) == some ·) then
      if ← withReducible (isDefEq (ac.getArg! 0) target) then return some a
  return none

private meta def mkAdd4Eq (addr1 addr2 : Expr) : Expr :=
  let (base, k) := splitAddr addr1
  if k == 0 then mkRefl bv64Ty addr2
  else mkApp5 (mkConst ``bv64_add_const_fold) base (mkBv 64 k) (mkBv 64 4) (mkBv 64 (k + 4)) mkTrueRefl

private meta def stepMemOp (callees ab op rest env P k : Expr) (g : MVarId) : TacticM Unit := do
  let op := op.cleanupAnnotations; let atoms := collectAtoms P
  let commit (newEnv newP : Expr) (mkPrf : Expr → MetaM Expr) : TacticM Unit := do
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv newP k)
    g.assign (← mkPrf next); setGoals [next.mvarId!]
  let mkU32 (addr v : Expr) := mkApp3 (mkConst ``AtomSep.ptsToU32) addr (mkConst ``AtomSep.Dfrac.full) v
  if op.isAppOfArity ``VDec.IR.Op.load 4 then
    let w := (op.getArg! 0).cleanupAnnotations; let aIdxE := op.getArg! 3
    let target := unpackI64 (envNth? env (getNat? aIdxE).get!).get!
    if w.isConstOf ``Arm64.MemWidth.W32 then
      let some a ← findAtom atoms ``AtomSep.ptsToU32 3 target | throwError "ir_hacl: load32 @ {target}"
      let (r, hent) ← pull1 P a
      commit (mkValCons (mkApp (mkConst ``VDec.IR.Val.i32) (a.getArg! 2)) env) (mkSep a r)
        fun next => mkAppOptM ``VDec.IR.wpOps_load32_u32 #[callees, ab, aIdxE, rest, env, P, r, a.getArg! 1, a.getArg! 2, k, hent, next]
    else if let some a ← findAtom atoms ``AtomSep.ptsToU64 3 target then
      let (r, hent) ← pull1 P a
      commit (mkValCons (mkApp (mkConst ``VDec.IR.Val.i64) (a.getArg! 2)) env) (mkSep a r)
        fun next => mkAppOptM ``VDec.IR.wpOps_load64 #[callees, ab, aIdxE, rest, env, P, r, a.getArg! 1, a.getArg! 2, k, hent, next]
    else
      let (base, off) := splitAddr target; let target2 ← mkAddC64 base (off + 4)
      let some a1 ← findAtom atoms ``AtomSep.ptsToU32 3 target | throwError "ir_hacl: loadP1 @ {target}"
      let some a2 ← findAtom atoms ``AtomSep.ptsToU32 3 target2 | throwError "ir_hacl: loadP2 @ {target2}"
      let (r, hent) ← pull2 P a1 a2; let v1 := a1.getArg! 2; let v2 := a2.getArg! 2
      let packed ← mkAppM ``HOr.hOr #[mkZext32 v1, ← mkAppM ``HShiftLeft.hShiftLeft #[mkZext32 v2, mkNatLit 32]]
      commit (mkValCons (mkApp (mkConst ``VDec.IR.Val.i64) packed) env) (mkSep a1 (mkSep a2 r))
        fun next => mkAppOptM ``VDec.IR.wpOps_loadPair32_as64_pair
          #[callees, ab, aIdxE, rest, env, P, r, a1.getArg! 0, a2.getArg! 0, a1.getArg! 1, v1, v2, k,
            mkRefl bv64Ty (a1.getArg! 0), mkAdd4Eq (a1.getArg! 0) (a2.getArg! 0), hent, next]
  else if op.isAppOfArity ``VDec.IR.Op.store 3 then
    let w := (op.getArg! 0).cleanupAnnotations; let aIdxE := op.getArg! 1; let vIdxE := op.getArg! 2
    let target := unpackI64 (envNth? env (getNat? aIdxE).get!).get!
    if w.isConstOf ``Arm64.MemWidth.W32 then
      let (_, newV, hv?) := unpackI32Eq (envNth? env (getNat? vIdxE).get!).get!
      let hvPrf := hv?.getD (mkRefl bv32Ty newV)
      if let some a ← findAtom atoms ``AtomSep.ptsToU32 3 target then
        let (r, hent) ← pull1 P a
        commit env (mkSep (mkU32 (a.getArg! 0) newV) r) fun next => mkAppOptM ``wpOps_store32_k
          #[callees, ab, aIdxE, vIdxE, rest, env, P, r, a.getArg! 2, newV, k, hvPrf, hent, next]
      else if let some a ← findAtom atoms ``AtomSep.ptsToUninit 2 target (some 4) then
        let (r, hent) ← pull1 P a
        commit env (mkSep (mkU32 (a.getArg! 0) newV) r) fun next => mkAppOptM ``wpOps_store32_uninit_k
          #[callees, ab, aIdxE, vIdxE, rest, env, P, r, newV, k, hvPrf, hent, next]
      else throwError "ir_hacl: store32 @ {target}"
    else
      let val64 := unpackI64 (envNth? env (getNat? vIdxE).get!).get!
      if let some a ← findAtom atoms ``AtomSep.ptsToUninit 2 target (some 8) then
        let (r, hent) ← pull1 P a
        commit env (mkSep (mkApp3 (mkConst ``AtomSep.ptsToU64) (a.getArg! 0) (mkConst ``AtomSep.Dfrac.full) val64) r)
          fun next => mkAppOptM ``VDec.IR.wpOps_store64_uninit #[callees, ab, aIdxE, vIdxE, rest, env, P, r, k, hent, next]
      else
        let some (v1, v2) := unpackPackedPair? val64 | throwError "ir_hacl: storePair32 val {val64}"
        let hv1 := mkApp2 (mkConst ``VDec.IR.packPair32_lo) v1 v2; let hv2 := mkApp2 (mkConst ``VDec.IR.packPair32_hi) v1 v2
        let (base, off) := splitAddr target; let target2 ← mkAddC64 base (off + 4)
        if let (some a1, some a2) := (← findAtom atoms ``AtomSep.ptsToU32 3 target, ← findAtom atoms ``AtomSep.ptsToU32 3 target2) then
          let (r, hent) ← pull2 P a1 a2; let ad1 := a1.getArg! 0; let ad2 := a2.getArg! 0
          commit env (mkSep (mkU32 ad1 v1) (mkSep (mkU32 ad2 v2) r)) fun next => mkAppOptM ``VDec.IR.wpOps_storePair32_as64_pair
            #[callees, ab, aIdxE, vIdxE, rest, env, P, r, ad1, ad2, a1.getArg! 2, a2.getArg! 2, v1, v2, k,
              mkRefl bv64Ty ad1, mkAdd4Eq ad1 ad2, hv1, hv2, hent, next]
        else if let (some a1, some a2) := (← findAtom atoms ``AtomSep.ptsToUninit 2 target (some 4), ← findAtom atoms ``AtomSep.ptsToUninit 2 target2 (some 4)) then
          let (r, hent) ← pull2 P a1 a2; let ad1 := a1.getArg! 0; let ad2 := a2.getArg! 0
          commit env (mkSep (mkU32 ad1 v1) (mkSep (mkU32 ad2 v2) r)) fun next => mkAppOptM ``wpOps_storePair32_uninit4
            #[callees, ab, aIdxE, vIdxE, rest, env, P, r, ad1, ad2, v1, v2, k,
              mkRefl bv64Ty ad1, mkAdd4Eq ad1 ad2, hv1, hv2, hent, next]
        else throwError "ir_hacl: storePair32 @ {target}"
  else throwError "ir_hacl: unhandled op {op}"

local elab "ir_hacl_run " hb:ident : tactic => withMainContext do
  let hblock ← getFVarFromUserName hb.getId
  for _ in [0:5000] do
    let g ← getMainGoal; let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``VDec.IR.IRReaches 8 then
      let some bid := getNat? (gTy.getArg! 4) | break
      let blkConst := mkConst (`GeneratedLean.VDec.HaclSha256UpdateDecomp ++ Name.mkSimple s!"haclSha256Update_ir_{bid}")
      let fn := gTy.getArg! 0; let callees := gTy.getArg! 1; let ab := gTy.getArg! 2
      let post := gTy.getArg! 3; let bidE := gTy.getArg! 4; let args := gTy.getArg! 5; let P := gTy.getArg! 6
      let tailPost := gTy.getArg! 7
      let hbPrf := mkRefl (mkApp (mkConst ``Option [0]) (mkConst ``VDec.IR.BasicBlock))
        (mkApp2 (mkConst ``Option.some [0]) (mkConst ``VDec.IR.BasicBlock) blkConst)
      let blkVal := peelLet (← getConstInfo blkConst.constName!).value!
      let mut revVals : List Expr := []; let mut cur := args.cleanupAnnotations
      while cur.isAppOfArity ``List.cons 3 do revVals := cur.getArg! 1 :: revVals; cur := (cur.getArg! 2).cleanupAnnotations
      let envE := revVals.foldr mkValCons mkValNil
      let valListTy := mkApp (mkConst ``List [0]) valTy
      let sepTy := mkConst ``AtomSep.SepProp
      let mkRet (f : Expr) := withLocalDeclD `rv valListTy fun rv =>
        withLocalDeclD `Q sepTy fun Q => mkLambdaFVars #[rv, Q] (mkApp2 (mkConst ``AtomSep.Entails) Q (mkApp f rv))
      let onJ ← withLocalDeclD `nextBid (mkConst ``VDec.IR.BlockId) fun nextBid =>
        withLocalDeclD `nextArgs valListTy fun nextArgs =>
        withLocalDeclD `P' sepTy fun P' =>
          mkLambdaFVars #[nextBid, nextArgs, P']
            (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, nextBid, nextArgs, P', tailPost])
      let onR ← mkRet post; let onTR ← mkRet tailPost
      let allocas := mkApp (mkConst ``VDec.IR.IRFn.allocas) fn
      let k ← withLocalDeclD `e valListTy fun e =>
        withLocalDeclD `Q sepTy fun Q =>
          mkLambdaFVars #[e, Q] (mkAppN (mkConst ``VDec.IR.wpTerm) #[callees, onJ, onR, blkVal.getArg! 2, e, Q, allocas, ab, onTR])
      let next ← mkFreshExprSyntheticOpaqueMVar (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab (blkVal.getArg! 1) envE P k)
      g.assign (← mkAppOptM ``VDec.IR.IRReaches.step #[fn, callees, ab, post, tailPost, bidE, args, P, blkConst, hbPrf, next])
      setGoals [next.mvarId!]
    else if gTy.isAppOfArity ``VDec.IR.wpOps 6 then
      let callees := gTy.getArg! 0; let ab := gTy.getArg! 1; let ops := peelLet (gTy.getArg! 2)
      let env := gTy.getArg! 3; let P := gTy.getArg! 4; let k := gTy.getArg! 5
      if ops.isAppOfArity ``List.cons 3 then
        let op := peelLet (ops.getArg! 1); let rest := ops.getArg! 2
        if op.isAppOfArity ``VDec.IR.Op.pure 2 then stepPureOp callees ab (op.getArg! 0) (op.getArg! 1) rest env P k hblock g
        else stepMemOp callees ab op rest env P k g
      else if ops.isAppOfArity ``List.nil 1 then
        let body := k.bindingBody!.bindingBody!.cleanupAnnotations
        let termE := peelLet (body.getArg! 3)
        if termE.isAppOfArity ``VDec.IR.Term.jump 2 then
          let tgt := termE.getArg! 0; let argIdxsE := termE.getArg! 1
          let some idxs := getNatList? argIdxsE | break
          let nextArgs := idxs.foldr (fun i acc => mkValCons (envNth? env i).get! acc) mkValNil
          let next ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (body.getArg! 1) tgt nextArgs P).headBeta
          g.assign (← mkAppOptM ``VDec.IR.wpOps_nil_jump_intro
            #[callees, ab, body.getArg! 7, env, P, body.getArg! 1, body.getArg! 2, body.getArg! 6, body.getArg! 8, tgt, argIdxsE, next])
          setGoals [next.mvarId!]
        else break
      else break
    else break

/-! ## 3. Public `AbiCallOk` Theorems -/

/-- `AbiCallOk` for `libcrux_sha2::hacl::sha256_update` at its atom address. -/
theorem hacl_sha256_update_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.id)
      ctx
      (haclSha256UpdateSpec blkA dqBlk bs stA st) := by
  refine VDec.Lift.liftFnAtom_abi_sound
    rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
    GeneratedLean.VDec.HaclSha256UpdateDecomp.haclSha256UpdateMachCFG
    GeneratedLean.VDec.HaclSha256UpdateDecomp.haclSha256UpdateHints
    GeneratedLean.VDec.HaclSha256UpdateDecomp.haclSha256UpdateIR
    (VDec.Lift.calleeEnvEmpty pl []) (haclSha256UpdateSpec blkA dqBlk bs stA st)
    4 0 hcode
    GeneratedLean.VDec.HaclSha256UpdateDecomp.haclSha256Update_decompiled
    GeneratedLean.VDec.HaclSha256UpdateDecomp.haclSha256Update_all64
    rfl rfl rfl rfl {} VDec.Lift.calleeAbiEnv_empty ?_
  apply VDec.Lift.irFnOk_abi4; intro ab a0 a1 a2 a3
  have halloc : VDec.IR.allocasUninit ab
      GeneratedLean.VDec.HaclSha256UpdateDecomp.haclSha256UpdateIR.allocas 0 =
      ptsToUninit (ab 0) 56 ∗ emp := rfl
  dsimp only [haclSha256UpdateSpec]; rw [halloc, sepConj_assoc]
  apply VDec.IR.IRReaches.pure_left
  rintro ⟨rfl, hx1_len, hbs64, hbnd_blk0, rfl, hx3_ge8, hbnd_st⟩
  let block := bs.take 64
  have hblock : block.length = 64 := by dsimp [block]; rw [List.length_take]; omega
  have hbs_split : ptsTo a0 dqBlk bs = (ptsTo a0 dqBlk block ∗ ptsTo (a0 + 64#64) dqBlk (bs.drop 64)) := by
    conv_lhs => rw [← List.take_append_drop 64 bs]
    rw [AtomSep.ptsTo_append (by rw [List.length_take, List.length_drop]; omega), hblock]
  iterate 17 (ir_enter; ir_branch_bv hls; · exfalso; rw [decide_eq_true_eq] at hls; simp only [BitVec.toNat_ofNat] at hls; omega)
  conv => arg 7; rw [hbs_split, ptsTo_block64_eq_cells32 a0 dqBlk block hblock,
      ptsTo_shaStateBytes_eq_cells32 a2 .full st, uninit56_split (ab 0),
      sha256A_3 st.toList block, sha256A_2 st.toList block,
      sha256A_1 st.toList block, sha256A_0 st.toList block,
      sha256E_3 st.toList block, sha256E_2 st.toList block,
      sha256E_1 st.toList block, sha256E_0 st.toList block]
  ir_hacl_run hblock
  apply VDec.IR.wpOps_bupd (Q :=
      ptsTo a0 dqBlk bs ∗ ptsTo a2 .full (shaStateBytes (sha256CompressState st block)) ∗ ptsToUninit (ab 0) 56)
  · rw [hbs_split, ptsTo_block64_eq_cells32 a0 dqBlk block hblock,
        ptsTo_shaStateBytes_eq_cells32 a2 .full (sha256CompressState st block),
        sha256CompressState_toList, sha256CompressBlock_eq_sha256AE st.toList block st.2,
        uninit56_split (ab 0)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    sep_frame
  · apply VDec.IR.wpOps_nil_ret_intro
    dsimp only [VDec.IR.envGetList]; ir_abi_simp; sep_frame

/-- `AbiCallOk` for `libcrux_sha2::hacl::sha256_update` at `pl.symAddr haclSha256UpdateSym`. -/
theorem hacl_sha256_update_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hsym : pl.symAddr haclSha256UpdateSym =
      pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateSym) ctx
      (haclSha256UpdateSpec blkA dqBlk bs stA st) := by
  rw [hsym]; exact hacl_sha256_update_atom_ok blkA dqBlk bs stA st hcode

end LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate
