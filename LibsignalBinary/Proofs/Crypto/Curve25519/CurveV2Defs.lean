/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.IPM
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public meta import Lean
public meta import ProofLib.VDec.V2

/-!
# Shared ProofLib V2 Helpers for `Crypto.Curve25519` (`CurveV2Defs`)

Private internal helpers shared across ProofLib V2 proofs under
`LibsignalBinary/Proofs/Crypto/Curve25519/`. Imported privately (`import`, never
`public import`) so `ProofLib.VDec.V2` and `ProofLib.IPM` never leak into spec seams.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add affine_elim sepConj_assoc)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs
  CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide mask51 bias16_0 bias16_k fe51Bytes fe51ToFp length_fe51Bytes
  fe51WeakReduce fe51Quot fe51CanonFromWeak fe51CanonLimbs
  packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (Completed51Point completed51Bytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
)
open VerifiedLibraries.Common (fpMul fpPow natToLeBytes)

/-! ## 1. `Fe51` Spatial Layouts, Byte Splitting, Veneer & `CallSig` Helpers -/

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have h0 : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]
  have h64 : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  unfold leBytes128; rw [h0, h64]

private theorem ptsTo_pair64_eq_le128 (p : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    (ptsTo p dq (leBytes64 lo) ∗ ptsTo (p + 8#64) dq (leBytes64 hi)) =
      ptsTo p dq (leBytes128 (hi ++ lo)) := by
  rw [leBytes128_append64, ptsTo_append (by simp [leBytes64]), AtomSep.Pure.leBytes64_length]

theorem fe51Bytes_eq_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (leBytes64 fe.l0) ∗ ptsTo (p + 8#64) dq (leBytes64 fe.l1) ∗
       ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗ ptsTo (p + 24#64) dq (leBytes64 fe.l3) ∗
       ptsTo (p + 32#64) dq (leBytes64 fe.l4)) := by
  dsimp only [fe51Bytes]
  simp only [List.append_assoc]
  iterate 4 (rw [ptsTo_append (by simp [leBytes64]), AtomSep.Pure.leBytes64_length])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- `Fe51` laid out as 5 raw `ptsTo _ dq (leBytes64 _)` chunks with `(p + 16#64) + 8#64`. -/
@[expose] def fe51PtsToPair64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) : SepProp :=
  ptsTo p dq (leBytes64 fe.l0) ∗
  ptsTo (p + 8#64) dq (leBytes64 fe.l1) ∗
  ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
  ptsTo ((p + 16#64) + 8#64) dq (leBytes64 fe.l3) ∗
  ptsTo (p + 32#64) dq (leBytes64 fe.l4)

theorem fe51Bytes_eq_ptsToPair64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) = fe51PtsToPair64 p dq fe := by
  rw [fe51Bytes_eq_u64x5]; dsimp only [fe51PtsToPair64]
  rw [show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]

theorem fe51Bytes_split_pair64 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) ⊢
      ptsTo p dq (leBytes64 fe.l0) ∗
      ptsTo (p + 8#64) dq (leBytes64 fe.l1) ∗
      ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
      ptsTo ((p + 16#64) + 8#64) dq (leBytes64 fe.l3) ∗
      ptsTo (p + 32#64) dq (leBytes64 fe.l4) :=
  Entails.of_eq (fe51Bytes_eq_ptsToPair64 p dq fe)

theorem fe51Uninit40_pair64 (p : BitVec 64) :
    ptsToUninit p 40 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
  rw [show (40 : Nat) = 16 + (16 + 8) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

/-- `Fe51` laid out as two raw 128-bit `leBytes128` chunks plus limb 4 for `loadPairQ`/`storeQ`. -/
@[expose] def fe51PtsToQ (p : BitVec 64) (dq : Dfrac) (fe : Fe51) : SepProp :=
  ptsTo p dq (leBytes128 (fe.l1 ++ fe.l0)) ∗
  ptsTo (p + 16#64) dq (leBytes128 (fe.l3 ++ fe.l2)) ∗
  ptsTo (p + 32#64) dq (leBytes64 fe.l4)

theorem fe51Bytes_eq_ptsToQ (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) = fe51PtsToQ p dq fe := by
  dsimp only [fe51PtsToQ]
  rw [← ptsTo_pair64_eq_le128 p, ← ptsTo_pair64_eq_le128 (p + 16#64), fe51Bytes_eq_u64x5]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem fe51Bytes_split_q (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) ⊢
      ptsTo p dq (leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + 16#64) dq (leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + 32#64) dq (leBytes64 fe.l4) :=
  Entails.of_eq (fe51Bytes_eq_ptsToQ p dq fe)

theorem fe51Bytes_eq_ptsToQ_hi (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (leBytes64 fe.l0) ∗
       ptsTo (p + 8#64) dq (leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (p + 24#64) dq (leBytes128 (fe.l4 ++ fe.l3))) := by
  rw [← ptsTo_pair64_eq_le128 (p + 8#64), ← ptsTo_pair64_eq_le128 (p + 24#64), fe51Bytes_eq_u64x5]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem fe51Bytes_eq_ptsToQ_mid (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + 16#64) dq (leBytes64 fe.l2) ∗
       ptsTo (p + 24#64) dq (leBytes128 (fe.l4 ++ fe.l3))) := by
  rw [← ptsTo_pair64_eq_le128 p, ← ptsTo_pair64_eq_le128 (p + 24#64), fe51Bytes_eq_u64x5]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem fe51_reclaim (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 :=
  length_fe51Bytes fe ▸ ptsTo_uninit_of_full p (fe51Bytes fe)

theorem bupd_ptsTo_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  h ▸ ptsTo_uninit_of_full p bs

theorem fe51_split_off (p : BitVec 64) (off : Nat) (fe : Fe51) (dq : Dfrac := .full) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (leBytes64 fe.l0) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (leBytes64 fe.l1) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (leBytes64 fe.l2) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (leBytes64 fe.l3) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (leBytes64 fe.l4) := by
  refine Entails.of_eq ?_
  rw [fe51Bytes_eq_u64x5]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fe51_join_off (p : BitVec 64) (off : Nat) (fe : Fe51) (dq : Dfrac := .full) :
    ptsTo (p + BitVec.ofNat 64 off) dq (leBytes64 fe.l0) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (leBytes64 fe.l1) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (leBytes64 fe.l2) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (leBytes64 fe.l3) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (leBytes64 fe.l4) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  refine Entails.of_eq ?_
  rw [fe51Bytes_eq_u64x5]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptr_off_bnd {N : Nat} {ptr : BitVec 64} (hb : ptr.toNat + N ≤ 2 ^ 64)
    {off sz : Nat} (hle : off + sz ≤ N := by decide) (hsz : 0 < sz := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hlt : ptr.toNat < 2 ^ 64 := ptr.isLt
  have h1 : (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem ab_slot_bnd {N : Nat} {base : BitVec 64} (hab : base.toNat + N ≤ Arm64.USER_VA_LIMIT)
    {off sz : Nat} (hle : off + sz ≤ N := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hU : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptsToUninit8_eq (p : BitVec 64) :
    ptsToUninit p 8 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
       ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗ ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1) := by
  rw [show (8 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem ptsTo_cons_byte (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) (bs : List (BitVec 8))
    (h : bs.length < 2 ^ 64 - 1) :
    ptsTo p dq (b :: bs) = (ptsTo p dq [b] ∗ ptsTo (p + 1#64) dq bs) := by
  change ptsTo p dq ([b] ++ bs) = _; rw [ptsTo_append (by simp; omega)]; rfl

theorem ptsTo_split_prefix (p : BitVec 64) (dq : Dfrac) (pref rest : List (BitVec 8))
    (h : pref.length + rest.length ≤ 2 ^ 64) :
    ptsTo p dq (pref ++ rest) =
      (ptsTo p dq pref ∗ ptsTo (p + BitVec.ofNat 64 pref.length) dq rest) :=
  ptsTo_append h

theorem atomVeneersLoaded_of_offsets {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} (offs : List Nat)
    (hcov : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ offs)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx)
    (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (hcov r hr hk))

private theorem finRange8_take1 : List.take 1 (List.finRange 8) = [⟨0, by decide⟩] := by decide
private theorem finRange8_take2 :
    List.take 2 (List.finRange 8) = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
private theorem finRange8_take3 :
    List.take 3 (List.finRange 8) = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide

theorem sret1_readArgs (s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.sret 1 s f).readArgs rb = [.gpr rb.x8, .gpr rb.x0] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.sret,
    AtomSep.ABI.V2.RegLoc.gprs, finRange8_take1, List.map, AtomSep.ABI.V2.RegLoc.read]

theorem sret2_readArgs (s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.sret 2 s f).readArgs rb = [.gpr rb.x8, .gpr rb.x0, .gpr rb.x1] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.sret,
    AtomSep.ABI.V2.RegLoc.gprs, finRange8_take2, List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c1_readArgs (r s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c 1 r s f).readArgs rb = [.gpr rb.x0] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs, finRange8_take1, List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c2_readArgs (r s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c 2 r s f).readArgs rb = [.gpr rb.x0, .gpr rb.x1] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs, finRange8_take2, List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c3_readArgs (r s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c 3 r s f).readArgs rb = [.gpr rb.x0, .gpr rb.x1, .gpr rb.x2] := by
  simp only [AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs, finRange8_take3, List.map, AtomSep.ABI.V2.RegLoc.read]

theorem c_readRets1 (n s : Nat) (f : AtomSep.AbiFlavor) (rb : AtomSep.MachineRegs) :
    (AtomSep.ABI.V2.CallSig.c n 1 s f).readRets rb = [.gpr rb.x0] := by
  simp only [AtomSep.ABI.V2.CallSig.readRets, AtomSep.ABI.V2.CallSig.c,
    AtomSep.ABI.V2.RegLoc.gprs, finRange8_take1, List.map, AtomSep.ABI.V2.RegLoc.read]

/-! ## 2. Shared V2 Callee Contracts & O(1) Call Wrappers -/

abbrev subtleBlackBoxU8CallSpec : CallSpec :=
  CallSpec.fn1 (stackNeed := 16)
    (pre := fun _ => emp)
    (post := fun x0 ret => ⌜ret = (x0.truncate 8).zeroExtend 64⌝)

theorem subtleBlackBoxU8_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (hbb : AtomSep.AbiCallOk onExit addr ctx
      LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base.subtleBlackBoxU8Spec) :
    ctx ⊢ FnSpecAt onExit addr subtleBlackBoxU8CallSpec := by
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => AtomSep.Entails.rfl) (fun _ _ _ => ?_) hbb
  dsimp only [LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base.subtleBlackBoxU8Spec,
    subtleBlackBoxU8CallSpec, CallSpec.fn1]
  rw [c1_readArgs, c_readRets1]; exact AtomSep.Entails.rfl

section CallWrappers
local macro "v64 " env:term:max i:term:max : term =>
  `(AtomSep.ABI.V2.AbiVal.as64 (VDec.V2.abiValOfVal (VDec.IR.envGet $env $i)))

theorem wpOps_call_bb {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {fnAddr : BitVec 64}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 1 1 subtleBlackBoxU8CallSpec.sig false (cfg.symSimdSig sym).1 0 = true) :
    (FnSpecAt onExit fnAddr subtleBlackBoxU8CallSpec ∗
     VDec.V2.wpOps onExit cfg allocaBase rest
       (.i64 (((v64 env i0).truncate 8).zeroExtend 64) :: env) K) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0] 1 0 :: rest) env K := by
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_1 subtleBlackBoxU8CallSpec hchk)
  rw [haddr]
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, subtleBlackBoxU8CallSpec, CallSpec.fn1,
    CallSpec.a64, CallSpec.listGetD]
  iStart as [#hfn hwp]; iSplitL []; · iExact hfn
  iSplitL []; · iPureIntro
  iIntros r %hr; dsimp only [AtomSep.ABI.V2.AbiVal.as64] at hr; rw [hr]; iExact hwp

abbrev fe51MulCallSpec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : CallSpec :=
  CallSpec.sret2 (stackNeed := 224)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = ptrA ∧ x1 = ptrB ∧
        Fe51Wide a ∧ Fe51Wide b ∧
        outPtr.toNat + 40 ≤ 2 ^ 64 ∧ ptrA.toNat + 40 ≤ 2 ^ 64 ∧ ptrB.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo outPtr .full (fe51Bytes out)) ∗
      ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b))

theorem wpOps_call_fe51Mul {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 i2 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqA dqB : Dfrac) {a b : Fe51}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 224 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hmul : ∀ dst pA pB dA dB x y, AtomSep.AbiCallOk onExit fnAddr ctx (fe51MulSpec dst pA pB dA dB x y))
    (ha : Fe51Wide a) (hb : Fe51Wide b) :
    (⌜(v64 env i0).toNat + 40 ≤ 2 ^ 64 ∧ (v64 env i1).toNat + 40 ≤ 2 ^ 64 ∧
      (v64 env i2).toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗ ptsToUninit (v64 env i0) 40 ∗
     ptsTo (v64 env i1) dqA (fe51Bytes a) ∗ ptsTo (v64 env i2) dqB (fe51Bytes b) ∗
     (∀ₛ out : Fe51, ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ -∗
       ptsTo (v64 env i0) .full (fe51Bytes out) -∗
       ptsTo (v64 env i1) dqA (fe51Bytes a) -∗ ptsTo (v64 env i2) dqB (fe51Bytes b) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  let outPtr := v64 env i0; let ptrA := v64 env i1; let ptrB := v64 env i2
  have hspec : ctx ⊢ FnSpecAt onExit fnAddr (fe51MulCallSpec outPtr ptrA ptrB dqA dqB a b) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ _ => Entails.rfl)
      (hmul outPtr ptrA ptrB dqA dqB a b)
    dsimp only [fe51MulSpec, fe51MulCallSpec, CallSpec.sret2]; rw [sret2_readArgs]; exact Entails.rfl
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51MulCallSpec outPtr ptrA ptrB dqA dqB a b) hchk)
  rw [haddr]; iStart as [%hbnd [#hctx [hoPts [hA [hB hK]]]]]
  iDestruct (hspec) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51MulCallSpec, CallSpec.sret2,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hA hB]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, ha, hb, hbnd.1, hbnd.2.1, hbnd.2.2⟩
    iFrame
  · iIntros [⟨out, [%hp hout]⟩ [hA hB]]
    iSpecialize hK with out; iApply hK; iSplitL []; · iPureIntro; exact hp
    iFrame

abbrev fe51Pow2kCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) : CallSpec :=
  CallSpec.sret2 (stackNeed := 96)
    (pre := fun sret x0 x1 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ x1.truncate 32 = BitVec.ofNat 32 k ∧
        0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧
        outPtr.toNat + 40 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ _ =>
      (AtomSep.sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
        ptsTo outPtr .full (fe51Bytes out)) ∗
      ptsTo inPtr dqIn (fe51Bytes fe))

theorem wpOps_call_fe51Pow2k {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 i2 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqIn : Dfrac) {fe : Fe51} (k : Nat)
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 3 0 (AtomSep.ABI.V2.CallSig.sret 2 96 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hpow : ∀ dst src dq x n, AtomSep.AbiCallOk onExit fnAddr ctx (fe51Pow2kSpec dst src dq x n))
    (hfe : Fe51Wide fe) (hk0 : 0 < k := by decide) (hk1 : k < 2 ^ 32 := by decide) :
    (⌜(v64 env i2).truncate 32 = BitVec.ofNat 32 k ∧
      (v64 env i0).toNat + 40 ≤ 2 ^ 64 ∧ (v64 env i1).toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗ ptsToUninit (v64 env i0) 40 ∗ ptsTo (v64 env i1) dqIn (fe51Bytes fe) ∗
     (∀ₛ out : Fe51, ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ -∗
       ptsTo (v64 env i0) .full (fe51Bytes out) -∗ ptsTo (v64 env i1) dqIn (fe51Bytes fe) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  let outPtr := v64 env i0; let inPtr := v64 env i1
  have hspec : ctx ⊢ FnSpecAt onExit fnAddr (fe51Pow2kCallSpec outPtr inPtr dqIn fe k) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ _ => Entails.rfl)
      (hpow outPtr inPtr dqIn fe k)
    dsimp only [fe51Pow2kSpec, fe51Pow2kCallSpec, CallSpec.sret2]; rw [sret2_readArgs]; exact Entails.rfl
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51Pow2kCallSpec outPtr inPtr dqIn fe k) hchk)
  rw [haddr]; iStart as [%hp [#hctx [hoPts [hIn hK]]]]
  iDestruct (hspec) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51Pow2kCallSpec, CallSpec.sret2,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hp.1, hk0, hk1, hfe, hp.2.1, hp.2.2⟩
    iFrame
  · iIntros [⟨out, [%houtp hout]⟩ hIn]
    iSpecialize hK with out; iApply hK; iSplitL []; · iPureIntro; exact houtp
    iFrame

abbrev fe51Pow22501CallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 1040)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = inPtr ∧ Fe51Wide fe ∧
        outPtr.toNat + 80 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ =>
      (AtomSep.sepExists fun t19 : Fe51 => AtomSep.sepExists fun t3 : Fe51 =>
        ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧
          fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
          fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
        ptsTo outPtr .full (fe51Bytes t19) ∗
        ptsTo (outPtr + 40#64) .full (fe51Bytes t3)) ∗
      ptsTo inPtr dqIn (fe51Bytes fe))

theorem wpOps_call_fe51Pow22501 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqIn : Dfrac) {fe : Fe51}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 0 (AtomSep.ABI.V2.CallSig.c 2 0 1040 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hpow : ∀ dst src dq x, AtomSep.AbiCallOk onExit fnAddr ctx (fe51Pow22501Spec dst src dq x))
    (hfe : Fe51Wide fe) :
    (⌜(v64 env i0).toNat + 80 ≤ 2 ^ 64 ∧ (v64 env i1).toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗ ptsToUninit (v64 env i0) 80 ∗ ptsTo (v64 env i1) dqIn (fe51Bytes fe) ∗
     (∀ₛ t19 t3 : Fe51,
       ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧
         fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
         fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ -∗
       ptsTo (v64 env i0) .full (fe51Bytes t19) -∗
       ptsTo (v64 env i0 + 40#64) .full (fe51Bytes t3) -∗
       ptsTo (v64 env i1) dqIn (fe51Bytes fe) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 0 0 :: rest) env K := by
  let outPtr := v64 env i0; let inPtr := v64 env i1
  have hspec : ctx ⊢ FnSpecAt onExit fnAddr (fe51Pow22501CallSpec outPtr inPtr dqIn fe) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ _ => Entails.rfl)
      (hpow outPtr inPtr dqIn fe)
    dsimp only [fe51Pow22501Spec, fe51Pow22501CallSpec, CallSpec.fn2_void]; rw [c2_readArgs]; exact Entails.rfl
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51Pow22501CallSpec outPtr inPtr dqIn fe) hchk)
  rw [haddr]; iStart as [%hbnd [#hctx [hoPts [hIn hK]]]]
  iDestruct (hspec) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51Pow22501CallSpec, CallSpec.fn2_void,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hfe, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros [⟨t19, ⟨t3, [%hp [ht19 ht3]]⟩⟩ hIn]
    iSpecialize hK with t19 t3; iApply hK; iSplitL []; · iPureIntro; exact hp
    iFrame

abbrev fe51ToBytesCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : CallSpec :=
  CallSpec.sret1 (stackNeed := 0)
    (pre := fun sret x0 =>
      ⌜sret = outPtr ∧ x0 = inPtr ∧ Fe51Wide fe ∧
        outPtr.toNat + 32 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ =>
      ptsTo outPtr .full (natToLeBytes 32 (fe51ToFp fe)) ∗ ptsTo inPtr dqIn (fe51Bytes fe))

theorem wpOps_call_fe51ToBytes {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqIn : Dfrac) {fe : Fe51}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 0 (AtomSep.ABI.V2.CallSig.sret 1 0 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (htb : ∀ dst src dq x, AtomSep.AbiCallOk onExit fnAddr ctx (fe51ToBytesSpec dst src dq x))
    (hfe : Fe51Wide fe) :
    (⌜(v64 env i0).toNat + 32 ≤ 2 ^ 64 ∧ (v64 env i1).toNat + 40 ≤ 2 ^ 64⌝ ∗
     ctx ∗ ptsToUninit (v64 env i0) 32 ∗ ptsTo (v64 env i1) dqIn (fe51Bytes fe) ∗
     (ptsTo (v64 env i0) .full (natToLeBytes 32 (fe51ToFp fe)) -∗
      ptsTo (v64 env i1) dqIn (fe51Bytes fe) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 0 0 :: rest) env K := by
  let outPtr := v64 env i0; let inPtr := v64 env i1
  have hspec : ctx ⊢ FnSpecAt onExit fnAddr (fe51ToBytesCallSpec outPtr inPtr dqIn fe) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ _ => Entails.rfl)
      (htb outPtr inPtr dqIn fe)
    dsimp only [fe51ToBytesSpec, fe51ToBytesCallSpec, CallSpec.sret1]; rw [sret1_readArgs]; exact Entails.rfl
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_0 (fe51ToBytesCallSpec outPtr inPtr dqIn fe) hchk)
  rw [haddr]; iStart as [%hbnd [#hctx [hoPts [hIn hK]]]]
  iDestruct (hspec) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51ToBytesCallSpec, CallSpec.sret1,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hoPts hIn]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hfe, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros [hout hIn]; iApply hK; iFrame

abbrev subtleCtEq32CallSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2 (stackNeed := 64)
    (pre := fun x0 x1 =>
      ⌜x0 = ptrA ∧ x1 = ptrB ∧ bsA.length = 32 ∧ bsB.length = 32 ∧
        ptrA.toNat + 32 ≤ 2 ^ 64 ∧ ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)
    (post := fun _ _ ret =>
      ⌜ret = if bsA == bsB then 1#64 else 0#64⌝ ∗
      ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB)

theorem wpOps_call_subtleCtEq32 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {sym i0 i1 : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    {ctx : SepProp} [SepPersistent ctx]
    {fnAddr : BitVec 64} (dqA dqB : Dfrac) {bsA bsB : List (BitVec 8)}
    (haddr : cfg.symAddr sym = fnAddr)
    (hchk : cfg.checkCall (some sym) 2 1 (AtomSep.ABI.V2.CallSig.c 2 1 64 .sysv) false
      (cfg.symSimdSig sym).1 0 = true)
    (hct : ∀ pA pB dA dB x y, AtomSep.AbiCallOk onExit fnAddr ctx (subtleCtEq32Spec pA pB dA dB x y))
    (hla : bsA.length = 32) (hlb : bsB.length = 32) :
    (⌜(v64 env i0).toNat + 32 ≤ 2 ^ 64 ∧ (v64 env i1).toNat + 32 ≤ 2 ^ 64⌝ ∗
     ctx ∗ ptsTo (v64 env i0) dqA bsA ∗ ptsTo (v64 env i1) dqB bsB ∗
     (ptsTo (v64 env i0) dqA bsA -∗ ptsTo (v64 env i1) dqB bsB -∗
       VDec.V2.wpOps onExit cfg allocaBase rest
         (.i64 (if bsA == bsB then 1#64 else 0#64) :: env) K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1] 1 0 :: rest) env K := by
  let ptrA := v64 env i0; let ptrB := v64 env i1
  have hspec : ctx ⊢ FnSpecAt onExit fnAddr (subtleCtEq32CallSpec ptrA ptrB dqA dqB bsA bsB) := by
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ _ => ?_)
      (hct ptrA ptrB dqA dqB bsA bsB)
    · dsimp only [subtleCtEq32Spec, subtleCtEq32CallSpec, CallSpec.fn2]; rw [c2_readArgs]; exact Entails.rfl
    · dsimp only [subtleCtEq32Spec, subtleCtEq32CallSpec, CallSpec.fn2]; rw [c_readRets1]; exact Entails.rfl
  refine AtomSep.Entails.trans ?_ (VDec.V2.wpOps_call_1 (subtleCtEq32CallSpec ptrA ptrB dqA dqB bsA bsB) hchk)
  rw [haddr]; iStart as [%hbnd [#hctx [hA [hB hK]]]]
  iDestruct (hspec) with [#hctx] as #hfn
  iSplitL []; · iExact hfn
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, subtleCtEq32CallSpec, CallSpec.fn2,
    CallSpec.a64, CallSpec.listGetD]
  iSplitL [hA hB]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hla, hlb, hbnd.1, hbnd.2⟩
    iFrame
  · iIntros r [%hr [hA hB]]
    dsimp only [AtomSep.ABI.V2.AbiVal.as64] at hr; rw [hr]; iApply hK; iFrame

end CallWrappers

/-! ## 3. Shared V2 Stepping Kernel Lemmas -/

theorem wpOps_pure_val {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {op : VDec.IR.PureOp} {argIdxs : List Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} {Δp Δs}
    (v : VDec.IR.Val)
    (hv : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) allocaBase op
      (VDec.IR.envGetList env argIdxs) = v)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (v :: env) K)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.pure op argIdxs :: rest) env K) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)) (by rw [hv]; exact h)

theorem wpOps_pure_bind64 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {op : VDec.IR.PureOp} {argIdxs : List Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} {Δp Δs}
    (e : BitVec 64)
    (he : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) allocaBase op
      (VDec.IR.envGetList env argIdxs) = .i64 e)
    (h : ∀ v : BitVec 64, v = e →
      AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
        (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i64 v :: env) K)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.pure op argIdxs :: rest) env K) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)) (by rw [he]; exact h e rfl)

theorem wpOps_pure_bind32 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {allocaBase : VDec.IR.AllocaId → BitVec 64} {op : VDec.IR.PureOp} {argIdxs : List Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} {Δp Δs}
    (e : BitVec 32)
    (he : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) allocaBase op
      (VDec.IR.envGetList env argIdxs) = .i32 e)
    (h : ∀ v : BitVec 32, v = e →
      AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
        (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase rest (.i32 v :: env) K)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase (.pure op argIdxs :: rest) env K) :=
  AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)) (by rw [he]; exact h e rfl)

theorem wpBlock_enter_env {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp} {bid : VDec.IR.BlockId}
    {args env : List VDec.IR.Val} {b : VDec.IR.BasicBlock} {Δp Δs}
    (hb : fn.blocks[bid]? = some b) (henv : args.reverse = env)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase b.ops env (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg
          (fun nextBid nextArgs => VDec.V2.wpBlock onExit cfg fn allocaBase post nextBid nextArgs tailPost)
          post b.term env' fn.allocas allocaBase tailPost))) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpBlockG VDec.V2.arm64V2Arch onExit cfg fn allocaBase post bid args tailPost) := by
  subst henv
  exact AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpBlockG_step (A := VDec.V2.arm64V2Arch) hb) h

theorem wpOps_jump_env {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {fn : VDec.IR.IRFn} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List VDec.IR.Val → SepProp} {nextBid : VDec.IR.BlockId}
    {argIdxs : List Nat} {env nextArgs : List VDec.IR.Val} {Δp Δs}
    (hargs : VDec.IR.envGetList env argIdxs = nextArgs)
    (h : AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpBlockG VDec.V2.arm64V2Arch onExit cfg fn allocaBase post nextBid nextArgs tailPost)) :
    AtomSep.IPM.EnvsEntails (L := VDec.V2.arm64V2Arch.logic) Δp Δs
      (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase [] env (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit cfg
          (fun nb na => VDec.V2.wpBlock onExit cfg fn allocaBase post nb na tailPost)
          post (.jump nextBid argIdxs) env' fn.allocas allocaBase tailPost)) := by
  subst hargs
  exact AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
    (AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
      (VDec.V2.wpTermG_jump (A := VDec.V2.arm64V2Arch)) h)

theorem sepExists_feed_env {Δp Δs Δs' : AtomSep.IPM.Env AtomSep.SepProp}
    {p : BitVec 64} {α : Type} {enc : α → List (BitVec 8)} {v : α} {K : α → SepProp}
    (hpull : AtomSep.IPM.Env.interp Δs = (ptsTo p .full (enc v) ∗ AtomSep.IPM.Env.interp Δs'))
    (h : AtomSep.IPM.EnvsEntails Δp Δs' (K v)) :
    AtomSep.IPM.EnvsEntails Δp Δs (AtomSep.sepExists fun x : α => ptsTo p .full (enc x) ∗ K x) := by
  unfold AtomSep.IPM.EnvsEntails at h ⊢; rw [hpull]
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro (fun x : α => ptsTo p .full (enc x) ∗ K x) v)
  iStart as [#hp [h1 h2]]; iSplitL [h1]; · iExact h1
  iApply (h); iSplitL []; · iExact hp
  iExact h2

theorem ipm_step_spatial_split2G (n1 n2 : String)
    {Δp Δs Δs' : AtomSep.IPM.Env AtomSep.SepProp} {P R1 R2 Q G : AtomSep.SepProp}
    (hpull : Δs.interp = (P ∗ Δs'.interp)) (hstep : (P ∗ ((R1 ∗ R2) -∗ Q)) ⊢ G)
    (hnext : AtomSep.IPM.EnvsEntails Δp (.mkNode (.mkNode Δs' (.leaf n1 R1)) (.leaf n2 R2)) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs G := by
  refine AtomSep.IPM.EnvsEntails.conseq_goal hstep
    (AtomSep.IPM.EnvsEntails.frame_spatial_left hpull AtomSep.Entails.rfl ?_)
  unfold AtomSep.IPM.EnvsEntails at hnext ⊢
  rw [AtomSep.IPM.Env.interp_mkNode, AtomSep.IPM.Env.interp_mkNode,
      AtomSep.IPM.Env.interp, AtomSep.IPM.Env.interp] at hnext
  apply AtomSep.sepImp_intro
  change (AtomSep.pers Δp.interp ∗ Δs'.interp) ∗ (R1 ∗ R2) ⊢ Q
  rw [AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc Δs'.interp R1 R2]; exact hnext

theorem evalPureOp_allocaAddr_zero (symAddr : Nat → BitVec 64)
    (allocaBase : VDec.IR.AllocaId → BitVec 64) (id : VDec.IR.AllocaId) (off : Int)
    (env : List VDec.IR.Val) (h0 : BitVec.ofInt 64 off = 0#64) :
    VDec.IR.evalPureOp symAddr allocaBase (.allocaAddr id off) (VDec.IR.envGetList env []) =
      .i64 (allocaBase id) := by simp [VDec.IR.evalPureOp, h0]

theorem evalPureOp_allocaAddr_lit (symAddr : Nat → BitVec 64)
    (allocaBase : VDec.IR.AllocaId → BitVec 64) (id : VDec.IR.AllocaId) (off : Int)
    (k : BitVec 64) (env : List VDec.IR.Val) (hk : BitVec.ofInt 64 off = k) :
    VDec.IR.evalPureOp symAddr allocaBase (.allocaAddr id off) (VDec.IR.envGetList env []) =
      .i64 (allocaBase id + k) := by simp [VDec.IR.evalPureOp, hk]

theorem bv32_zero_add_one : (0#32 : BitVec 32) + 1#32 = 1#32 := rfl
theorem bv64_add_const_assoc (p c1 c2 c3 : BitVec 64) (h : (c1 + c2 == c3) = true) :
    (p + c1) + c2 = p + c3 := by rw [BitVec.add_assoc, beq_iff_eq.mp h]
theorem bv64_add_const_zero (p c1 c2 : BitVec 64) (h : (c1 + c2 == 0#64) = true) :
    (p + c1) + c2 = p := by rw [BitVec.add_assoc, beq_iff_eq.mp h, BitVec.add_zero]
theorem bv64_add_zero_r (x : BitVec 64) : x + 0#64 = x := BitVec.add_zero x
theorem bv64_zero_add_l (x : BitVec 64) : 0#64 + x = x := BitVec.zero_add x
theorem bv64_zero_or (x : BitVec 64) : 0#64 ||| x = x := BitVec.zero_or
theorem bv64_or_zero_r (x : BitVec 64) : x ||| 0#64 = x := BitVec.or_zero
theorem eq_i64_of_eq {a b : BitVec 64} (h : a = b) : VDec.IR.Val.i64 a = VDec.IR.Val.i64 b :=
  congrArg VDec.IR.Val.i64 h
theorem eq_i32_of_eq {a b : BitVec 32} (h : a = b) : VDec.IR.Val.i32 a = VDec.IR.Val.i32 b :=
  congrArg VDec.IR.Val.i32 h
theorem bv64_and_lit (a b c : BitVec 64) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
theorem bv64_or_lit (a b c : BitVec 64) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
theorem bv32_and_lit (a b c : BitVec 32) (h : (a &&& b == c) = true) : a &&& b = c := beq_iff_eq.mp h
theorem bv32_or_lit (a b c : BitVec 32) (h : (a ||| b == c) = true) : a ||| b = c := beq_iff_eq.mp h
theorem bv_zext32_lit (a : BitVec 32) (c : BitVec 64)
    (h : (a.zeroExtend 64 == c) = true) : a.zeroExtend 64 = c := beq_iff_eq.mp h
theorem ubfm64_20_51_eq (x : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM 0#64 x 20 51 = (x >>> 20) &&& 0xffff_ffff#64 := by
  simp [Arm64.evalBitfield, show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl,
    show (51 : Nat) ≥ 20 by decide]

section FlatLemmas
variable {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
  {allocaBase : VDec.IR.AllocaId → BitVec 64}
  {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}

local notation "wpA" => VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg allocaBase

theorem wpOps_load8_flat {signed out64 : Bool} {addrIdx : Nat}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {v : VDec.IR.Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hv : VDec.IR.decodeLoadVal .B8 signed out64 [b] = v) :
    (ptsTo addr dq [b] ∗ (ptsTo addr dq [b] -∗ wpA rest (v :: env) K)) ⊢
    wpA (.load .B8 signed out64 addrIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (bs := [b]) rfl

theorem wpOps_load64_flat {addrIdx : Nat} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq (leBytes64 v) ∗ (ptsTo addr dq (leBytes64 v) -∗ wpA rest (.i64 v :: env) K)) ⊢
    wpA (.load .X64 false true addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .X64) (signed := false) (out64 := true) (addrIdx := addrIdx)
    (rest := rest) (env := env) (K := K) (dq := dq) (bs := leBytes64 v) (AtomSep.Pure.leBytes64_length v)
  rw [ha] at h; dsimp only [VDec.IR.decodeLoadVal] at h; rwa [AtomSep.Pure.word64OfBytesLE_leBytes64] at h

theorem wpOps_loadQ_flat {addrIdx : Nat} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 128}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) :
    (ptsTo addr dq (leBytes128 v) ∗ (ptsTo addr dq (leBytes128 v) -∗ wpA rest (.v128 v :: env) K)) ⊢
    wpA (.loadQ addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadQ (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs := leBytes128 v) (AtomSep.Pure.leBytes128_length v)
  rwa [ha, AtomSep.Pure.word128OfBytesLE_leBytes128] at h

theorem wpOps_store8_uninit_flat {addrIdx valIdx : Nat} {addr : BitVec 64} {b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) (hb : (VDec.IR.envGet env valIdx).as32.truncate 8 = b) :
    (ptsToUninit addr 1 ∗ (ptsTo addr .full [b] -∗ wpA rest env K)) ⊢
    wpA (.store .B8 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  dsimp only [Arm64.MemWidth.bytes, VDec.IR.encodeStoreVal] at h; rwa [ha, hb] at h

theorem wpOps_store8_full_flat {addrIdx valIdx : Nat} {addr : BitVec 64} {old b : BitVec 8}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) (hb : (VDec.IR.envGet env valIdx).as32.truncate 8 = b) :
    (ptsTo addr .full [old] ∗ (ptsTo addr .full [b] -∗ wpA rest env K)) ⊢
    wpA (.store .B8 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_full (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .B8) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
    (oldBs := [old]) rfl
  dsimp only [VDec.IR.encodeStoreVal] at h; rwa [ha, hb] at h

theorem wpOps_store64_uninit_flat {addrIdx valIdx : Nat} {addr v : BitVec 64}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) (hv : (VDec.IR.envGet env valIdx).as64 = v) :
    (ptsToUninit addr 8 ∗ (ptsTo addr .full (leBytes64 v) -∗ wpA rest env K)) ⊢
    wpA (.store .X64 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_uninit (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .X64) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
  dsimp only [Arm64.MemWidth.bytes, VDec.IR.encodeStoreVal] at h; rwa [ha, hv] at h

theorem wpOps_store64_full_flat {addrIdx valIdx : Nat} {addr old v : BitVec 64}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) (hv : (VDec.IR.envGet env valIdx).as64 = v) :
    (ptsTo addr .full (leBytes64 old) ∗ (ptsTo addr .full (leBytes64 v) -∗ wpA rest env K)) ⊢
    wpA (.store .X64 addrIdx valIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_store_full (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (w := .X64) (addrIdx := addrIdx) (valIdx := valIdx) (rest := rest) (env := env) (K := K)
    (oldBs := leBytes64 old) (AtomSep.Pure.leBytes64_length old)
  dsimp only [VDec.IR.encodeStoreVal] at h; rwa [ha, hv] at h

theorem wpOps_storeQ_uninit_flat {addrIdx valIdx : Nat} {addr : BitVec 64} {v : BitVec 128}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) (hv : (VDec.IR.envGet env valIdx).as128 = v) :
    (ptsToUninit addr 16 ∗ (ptsTo addr .full (leBytes128 v) -∗ wpA rest env K)) ⊢
    wpA (.storeQ addrIdx valIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_storeQ_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_storeQ_full_flat {addrIdx valIdx : Nat} {addr : BitVec 64} {old v : BitVec 128}
    (ha : (VDec.IR.envGet env addrIdx).as64 = addr) (hv : (VDec.IR.envGet env valIdx).as128 = v) :
    (ptsTo addr .full (leBytes128 old) ∗ (ptsTo addr .full (leBytes128 v) -∗ wpA rest env K)) ⊢
    wpA (.storeQ addrIdx valIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_storeQ_full (A := VDec.V2.arm64V2Arch) (AtomSep.Pure.leBytes128_length old)

theorem wpOps_loadPair64_flat {addrIdx : Nat} {addr1 addr2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 8#64 = addr2) :
    (ptsTo addr1 dq (leBytes64 v1) ∗ ptsTo addr2 dq (leBytes64 v2) ∗
      ((ptsTo addr1 dq (leBytes64 v1) ∗ ptsTo addr2 dq (leBytes64 v2)) -∗
        wpA rest (.i64 v2 :: .i64 v1 :: env) K)) ⊢
    wpA (.loadPair64 addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (AtomSep.Pure.leBytes64_length v1) (AtomSep.Pure.leBytes64_length v2)
  rwa [ha1, ha2, AtomSep.Pure.word64OfBytesLE_leBytes64, AtomSep.Pure.word64OfBytesLE_leBytes64] at h

theorem wpOps_loadPairQ_flat {addrIdx : Nat} {addr1 addr2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 16#64 = addr2) :
    (ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗
      ((ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2)) -∗
        wpA rest (.v128 v2 :: .v128 v1 :: env) K)) ⊢
    wpA (.loadPairQ addrIdx :: rest) env K := by
  have h := VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) (envCtx := onExit) (cfg := cfg)
    (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs1 := leBytes128 v1) (bs2 := leBytes128 v2) (AtomSep.Pure.leBytes128_length v1) (AtomSep.Pure.leBytes128_length v2)
  rwa [ha1, ha2, AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128] at h

theorem wpOps_storePair64_uninit16_flat {addrIdx val1Idx val2Idx : Nat} {addr1 addr2 v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 8#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as64 = v1) (hv2 : (VDec.IR.envGet env val2Idx).as64 = v2) :
    (ptsToUninit addr1 16 ∗ ((ptsTo addr1 .full (leBytes64 v1) ∗ ptsTo addr2 .full (leBytes64 v2)) -∗
      wpA rest env K)) ⊢
    wpA (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_storePair64_uninit8_flat {addrIdx val1Idx val2Idx : Nat} {addr1 addr2 v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 8#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as64 = v1) (hv2 : (VDec.IR.envGet env val2Idx).as64 = v2) :
    (ptsToUninit addr1 8 ∗ ptsToUninit addr2 8 ∗
      ((ptsTo addr1 .full (leBytes64 v1) ∗ ptsTo addr2 .full (leBytes64 v2)) -∗
        wpA rest env K)) ⊢
    wpA (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePair64_split_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_storePair64_full_flat {addrIdx val1Idx val2Idx : Nat} {addr1 addr2 old1 old2 v1 v2 : BitVec 64}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 8#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as64 = v1) (hv2 : (VDec.IR.envGet env val2Idx).as64 = v2) :
    (ptsTo addr1 .full (leBytes64 old1) ∗ ptsTo addr2 .full (leBytes64 old2) ∗
      ((ptsTo addr1 .full (leBytes64 v1) ∗ ptsTo addr2 .full (leBytes64 v2)) -∗
        wpA rest env K)) ⊢
    wpA (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]
  exact VDec.V2.wpOpsG_storePair64_full (A := VDec.V2.arm64V2Arch)
    (AtomSep.Pure.leBytes64_length old1) (AtomSep.Pure.leBytes64_length old2)

theorem wpOps_storePairQ_uninit32_flat {addrIdx val1Idx val2Idx : Nat}
    {addr1 addr2 : BitVec 64} {v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as128 = v1) (hv2 : (VDec.IR.envGet env val2Idx).as128 = v2) :
    (ptsToUninit addr1 32 ∗ ((ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2)) -∗
      wpA rest env K)) ⊢
    wpA (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePairQ_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_storePairQ_uninit16_flat {addrIdx val1Idx val2Idx : Nat}
    {addr1 addr2 : BitVec 64} {v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as128 = v1) (hv2 : (VDec.IR.envGet env val2Idx).as128 = v2) :
    (ptsToUninit addr1 16 ∗ ptsToUninit addr2 16 ∗
      ((ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2)) -∗
        wpA rest env K)) ⊢
    wpA (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePairQ_split_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_storePairQ_full_flat {addrIdx val1Idx val2Idx : Nat}
    {addr1 addr2 : BitVec 64} {old1 old2 v1 v2 : BitVec 128}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hv1 : (VDec.IR.envGet env val1Idx).as128 = v1) (hv2 : (VDec.IR.envGet env val2Idx).as128 = v2) :
    (ptsTo addr1 .full (leBytes128 old1) ∗ ptsTo addr2 .full (leBytes128 old2) ∗
      ((ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2)) -∗
        wpA rest env K)) ⊢
    wpA (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]
  exact VDec.V2.wpOpsG_storePairQ_full (A := VDec.V2.arm64V2Arch)
    (AtomSep.Pure.leBytes128_length old1) (AtomSep.Pure.leBytes128_length old2)
end FlatLemmas

/-! ## 4. Unified V2 Meta Tactics (`wp_step_dag`, `v2_step_flat`, `v2_enter_blk`, `v2_jump_fast`, `v2_bind_pure`) -/

private meta def mkBvFast (w n : Nat) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)

private meta def mkReflFast (ty e : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) ty e

private meta def mkTrueReflFast : Lean.Expr :=
  mkReflFast (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)

private meta def bvTy (w : Nat) : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit w)

private meta def mkHAdd64 (a b : Lean.Expr) : Lean.Expr :=
  let b64 := bvTy 64
  let hAddInst := Lean.mkApp2 (Lean.mkConst ``instHAdd [0]) b64
    (Lean.mkApp (Lean.mkConst ``BitVec.instAdd) (Lean.mkNatLit 64))
  Lean.mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0]) #[b64, b64, b64, hAddInst, a, b]

private meta def mkValList (vs : List Lean.Expr) : Lean.Expr :=
  let valTy := Lean.mkConst ``VDec.IR.Val
  vs.foldr (fun v acc => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy v acc)
    (Lean.mkApp (Lean.mkConst ``List.nil [0]) valTy)

private meta partial def getNatLitFast? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | y => match y.getAppFnArgs with
    | (``Nat.zero, #[]) => some 0
    | (``Nat.succ, #[a]) => (getNatLitFast? a).map (· + 1)
    | (``OfNat.ofNat, #[_, n, _]) => getNatLitFast? n
    | _ => none

private meta def getBvLitFast? (w : Nat) (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations.getAppFnArgs with
  | (``BitVec.ofNat, #[wE, n]) =>
    if getNatLitFast? wE == some w then (getNatLitFast? n).map (· % (2 ^ w)) else none
  | (``OfNat.ofNat, #[_, n, _]) => (getNatLitFast? n).map (· % (2 ^ w))
  | _ => none

private meta partial def getNatListFast? (e : Lean.Expr) : Option (List Nat) :=
  match e.cleanupAnnotations.getAppFnArgs with
  | (``List.nil, #[_]) => some []
  | (``List.cons, #[_, hd, tl]) => do return (← getNatLitFast? hd) :: (← getNatListFast? tl)
  | _ => none

private meta partial def listElemsFast? (e : Lean.Expr) : Option (Array Lean.Expr) :=
  let rec go (cur : Lean.Expr) (acc : Array Lean.Expr) : Option (Array Lean.Expr) :=
    match cur.cleanupAnnotations.getAppFnArgs with
    | (``List.nil, #[_]) => some acc
    | (``List.cons, #[_, hd, tl]) => go tl (acc.push hd)
    | _ => none
  go e #[]

private meta partial def flattenValList (e : Lean.Expr) : List Lean.Expr :=
  match e.cleanupAnnotations.getAppFnArgs with
  | (``List.cons, #[_, hd, tl]) => hd :: flattenValList tl
  | (``List.reverse, #[_, xs]) => (flattenValList xs).reverse
  | _ => []

private meta partial def unfoldLetsFast (e : Lean.Expr) : Lean.Expr :=
  match e.cleanupAnnotations with
  | .letE _ _ v b _ => unfoldLetsFast (b.instantiate1 (unfoldLetsFast v))
  | .app f a => .app (unfoldLetsFast f) (unfoldLetsFast a)
  | x => x

private meta def evalNatFast? (e : Lean.Expr) : Lean.MetaM (Option Nat) := do
  if let some n := getNatLitFast? e then return some n
  Lean.Meta.getNatValue? (← Lean.Meta.whnf e)

private meta def evalNatList? (e : Lean.Expr) : Lean.MetaM (Option (List Nat)) := do
  if let some r := getNatListFast? e then return some r
  let mut cur := e; let mut acc : Array Nat := #[]
  while true do
    cur ← Lean.Meta.whnf cur
    match cur.getAppFnArgs with
    | (``List.nil, _) => return some acc.toList
    | (``List.cons, #[_, hd, tl]) =>
      let some n ← evalNatFast? hd | return none
      acc := acc.push n; cur := tl
    | _ => return none
  return none

private meta def listElems? (e : Lean.Expr) : Lean.MetaM (Option (Array Lean.Expr)) := do
  if let some r := listElemsFast? e then return some r
  let mut cur := e; let mut acc : Array Lean.Expr := #[]
  while true do
    cur ← Lean.Meta.whnf cur
    match cur.getAppFnArgs with
    | (``List.nil, _) => return some acc
    | (``List.cons, #[_, hd, tl]) => acc := acc.push hd; cur := tl
    | _ => return none
  return none

private meta def evalIntLit? (e : Lean.Expr) : Lean.MetaM (Option Int) := do
  match e.cleanupAnnotations.getAppFnArgs with
  | (``Int.ofNat, #[n]) | (``OfNat.ofNat, #[_, n, _]) =>
    if let some k := getNatLitFast? n then return some (Int.ofNat k)
  | _ => pure ()
  let e ← Lean.Meta.whnf e
  if let some n := e.rawNatLit? then return some (Int.ofNat n)
  match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) => return (← Lean.Meta.whnf n).rawNatLit?.map Int.ofNat
  | (``Int.negSucc, #[n]) => return (← Lean.Meta.whnf n).rawNatLit?.map Int.negSucc
  | _ => return none

private meta def unVal (ctor fallback : Lean.Name) (v : Lean.Expr) : Lean.Expr :=
  match v.cleanupAnnotations.getAppFnArgs with
  | (nm, #[x]) => if nm == ctor then x else Lean.mkApp (Lean.mkConst fallback) v
  | _ => Lean.mkApp (Lean.mkConst fallback) v

/-- Fold `(p + c1) + c2` into `(newAddr, hEq)` where `hEq : (p + c1) + c2 = newAddr`. -/
private meta def foldAddConst64? (a b : Lean.Expr) : Option (Lean.Expr × Lean.Expr) := do
  let n2 ← getBvLitFast? 64 b
  let (``HAdd.hAdd, #[_, _, _, _, p, c1]) := a.cleanupAnnotations.getAppFnArgs | none
  let n1 ← getBvLitFast? 64 c1
  let n3 := (n1 + n2) % (2 ^ 64)
  if n3 == 0 then
    some (p, Lean.mkApp4 (Lean.mkConst ``bv64_add_const_zero) p c1 b mkTrueReflFast)
  else
    let c3 := mkBvFast 64 n3
    some (mkHAdd64 p c3, Lean.mkApp5 (Lean.mkConst ``bv64_add_const_assoc) p c1 b c3 mkTrueReflFast)

private meta def flatAddConst64 (addr1 : Lean.Expr) (stride : Nat) : Lean.Expr × Lean.Expr :=
  let strideBv := mkBvFast 64 stride
  match foldAddConst64? addr1 strideBv with
  | some r => r
  | none => let a2 := mkHAdd64 addr1 strideBv; (a2, mkReflFast (bvTy 64) a2)

private meta def tryAllocaAddr? (symAddr allocaBase op argIdxs env : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (``VDec.IR.PureOp.allocaAddr, #[id, off]) := op.cleanupAnnotations.getAppFnArgs | return none
  let argIdxs' ← if argIdxs.cleanupAnnotations.isAppOf ``List.nil then pure argIdxs else Lean.Meta.whnf argIdxs
  if !argIdxs'.isAppOf ``List.nil then return none
  let some z ← evalIntLit? off | return none
  let b64 := bvTy 64
  if z == 0 then
    let lhsOfInt := Lean.mkApp2 (Lean.mkConst ``BitVec.ofInt) (Lean.mkNatLit 64) off
    let rhs := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) (Lean.mkApp allocaBase id)
    return some (rhs, Lean.mkAppN (Lean.mkConst ``evalPureOp_allocaAddr_zero)
      #[symAddr, allocaBase, id, off, env, mkReflFast b64 lhsOfInt])
  else if z > 0 then
    let k := mkBvFast 64 z.toNat
    let rhs := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) (mkHAdd64 (Lean.mkApp allocaBase id) k)
    return some (rhs, Lean.mkAppN (Lean.mkConst ``evalPureOp_allocaAddr_lit)
      #[symAddr, allocaBase, id, off, k, env, mkReflFast b64 k])
  return none

private meta def mkI64 (e : Lean.Expr) : Lean.Expr := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) e
private meta def mkI32 (e : Lean.Expr) : Lean.Expr := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i32) e
private meta def mkZext (w1 w2 : Nat) (e : Lean.Expr) : Lean.Expr :=
  Lean.mkApp3 (Lean.mkConst ``BitVec.zeroExtend) (Lean.mkNatLit w1) (Lean.mkNatLit w2) e
private meta def mkTrunc (w1 w2 : Nat) (e : Lean.Expr) : Lean.Expr :=
  Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit w1) (Lean.mkNatLit w2) e
private meta def mkCondIte (ty cond fl t f : Lean.Expr) : Lean.Expr :=
  let cExpr := Lean.mkApp2 (Lean.mkConst ``Arm64.ConditionHolds) cond fl
  let cProp := Lean.mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool) cExpr (Lean.mkConst ``Bool.true)
  let dec := Lean.mkApp2 (Lean.mkConst ``instDecidableEqBool) cExpr (Lean.mkConst ``Bool.true)
  Lean.mkApp5 (Lean.mkConst ``ite [1]) ty cProp dec t f
private meta def mkArchEnt (arch Δp Δs Q : Lean.Expr) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
    #[Lean.mkConst ``AtomSep.SepProp,
      Lean.mkApp2 (Lean.mkConst ``VDec.V2.V2Arch.logic) (Lean.mkConst ``AtomSep.SepProp) arch, Δp, Δs, Q]
private meta def mkWpOpsConsEnt (arch onExit cfg allocaBase rest env K Δp Δs newVal : Lean.Expr) : Lean.Expr :=
  let newEnv := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``VDec.IR.Val) newVal env
  mkArchEnt arch Δp Δs (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG)
    #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, allocaBase, rest, newEnv, K])

private meta def evalCommonAlu64? (po : Lean.Expr) (vals : Array Lean.Expr) :
    Lean.MetaM (Option Lean.Expr) := do
  let un64 := unVal ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  let un32 := unVal ``VDec.IR.Val.i32 ``VDec.IR.Val.as32
  let unFl := unVal ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags
  match po.getAppFnArgs with
  | (``VDec.IR.PureOp.sub64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    return some (← Lean.Meta.mkAppM ``HSub.hSub #[un64 v0, un64 v1])
  | (``VDec.IR.PureOp.mul64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    return some (← Lean.Meta.mkAppM ``HMul.hMul #[un64 v0, un64 v1])
  | (``VDec.IR.PureOp.xor64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    return some (← Lean.Meta.mkAppM ``HXor.hXor #[un64 v0, un64 v1])
  | (``VDec.IR.PureOp.shl64Imm, #[nE]) =>
    let (some v0, some n) := (vals[0]?, getNatLitFast? nE) | return none
    return some (← Lean.Meta.mkAppM ``HShiftLeft.hShiftLeft #[un64 v0, Lean.mkNatLit (n % 64)])
  | (``VDec.IR.PureOp.lsr64Imm, #[nE]) =>
    let (some v0, some n) := (vals[0]?, getNatLitFast? nE) | return none
    return some (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[un64 v0, Lean.mkNatLit (n % 64)])
  | (``VDec.IR.PureOp.asr64Imm, #[nE]) =>
    let (some v0, some n) := (vals[0]?, getNatLitFast? nE) | return none
    return some (Lean.mkApp3 (Lean.mkConst ``BitVec.sshiftRight) (Lean.mkNatLit 64)
      (un64 v0) (Lean.mkNatLit (n % 64)))
  | (``VDec.IR.PureOp.madd64, #[]) =>
    let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | return none
    return some (← Lean.Meta.mkAppM ``HAdd.hAdd #[un64 v2, ← Lean.Meta.mkAppM ``HMul.hMul #[un64 v0, un64 v1]])
  | (``VDec.IR.PureOp.umaddl, #[]) =>
    let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | return none
    let prod ← Lean.Meta.mkAppM ``HMul.hMul #[mkZext 32 64 (un32 v0), mkZext 32 64 (un32 v1)]
    return some (← Lean.Meta.mkAppM ``HAdd.hAdd #[un64 v2, prod])
  | (``VDec.IR.PureOp.umulh, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    let prod ← Lean.Meta.mkAppM ``HMul.hMul #[mkZext 64 128 (un64 v0), mkZext 64 128 (un64 v1)]
    return some (mkTrunc 128 64 (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[prod, Lean.mkNatLit 64]))
  | (``VDec.IR.PureOp.zext8to64, #[]) =>
    let some v0 := vals[0]? | return none
    return some (mkZext 8 64 (mkTrunc 64 8 (un64 v0)))
  | (``VDec.IR.PureOp.adc64, #[]) =>
    let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | return none
    return some (Lean.mkApp4 (Lean.mkConst ``AtomSep.adcVal) (Lean.mkNatLit 64)
      (un64 v0) (un64 v1) (Lean.mkApp (Lean.mkConst ``Arm64.PState.c) (unFl v2)))
  | (``VDec.IR.PureOp.csel64, #[cond]) =>
    let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | return none
    return some (mkCondIte (bvTy 64) cond (unFl v2) (un64 v0) (un64 v1))
  | (``VDec.IR.PureOp.csinc64, #[cond]) =>
    let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | return none
    return some (mkCondIte (bvTy 64) cond (unFl v2) (un64 v0) (← Lean.Meta.mkAppM ``HAdd.hAdd #[un64 v1, mkBvFast 64 1]))
  | (``VDec.IR.PureOp.extr64, #[shE]) =>
    let (some v0, some v1, some sh) := (vals[0]?, vals[1]?, getNatLitFast? shE) | return none
    let app ← Lean.Meta.mkAppM ``HAppend.hAppend #[un64 v0, un64 v1]
    return some (mkTrunc 128 64 (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[app, Lean.mkNatLit (sh % 64)]))
  | _ => return none

private meta def foldBvBinLit? (w : Nat) (ctor eqLem litLem opNm : Lean.Name) (fn : Nat → Nat → Nat)
    (a b : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (some an, some bn) := (getBvLitFast? w a, getBvLitFast? w b) | return none
  let c := mkBvFast w (fn an bn)
  return some (Lean.mkApp (Lean.mkConst ctor) c,
    Lean.mkApp3 (Lean.mkConst eqLem) (← Lean.Meta.mkAppM opNm #[a, b]) c
      (Lean.mkApp4 (Lean.mkConst litLem) a b c mkTrueReflFast))

private meta def tryFoldPureLit? (po : Lean.Expr) (vals : Array Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let valTy := Lean.mkConst ``VDec.IR.Val
  let un64 := unVal ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  let un32 := unVal ``VDec.IR.Val.i32 ``VDec.IR.Val.as32
  let retRefl (v : Lean.Expr) := pure (some (v, mkReflFast valTy v))
  match po.getAppFnArgs with
  | (``VDec.IR.PureOp.const64, #[c]) => retRefl (mkI64 c)
  | (``VDec.IR.PureOp.const32, #[c]) => retRefl (mkI32 c)
  | (``VDec.IR.PureOp.const128, #[c]) => retRefl (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.v128) c)
  | (``VDec.IR.PureOp.and64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    foldBvBinLit? 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_and_lit ``HAnd.hAnd (· &&& ·) (un64 v0) (un64 v1)
  | (``VDec.IR.PureOp.or64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    let a := un64 v0; let b := un64 v1
    if let some r ← foldBvBinLit? 64 ``VDec.IR.Val.i64 ``eq_i64_of_eq ``bv64_or_lit ``HOr.hOr (· ||| ·) a b then
      return some r
    if getBvLitFast? 64 a == some 0 then
      return some (mkI64 b, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq)
        (← Lean.Meta.mkAppM ``HOr.hOr #[a, b]) b (Lean.mkApp (Lean.mkConst ``bv64_zero_or) b))
    if getBvLitFast? 64 b == some 0 then
      return some (mkI64 a, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq)
        (← Lean.Meta.mkAppM ``HOr.hOr #[a, b]) a (Lean.mkApp (Lean.mkConst ``bv64_or_zero_r) a))
    return none
  | (``VDec.IR.PureOp.and32, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    foldBvBinLit? 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_and_lit ``HAnd.hAnd (· &&& ·) (un32 v0) (un32 v1)
  | (``VDec.IR.PureOp.or32, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    foldBvBinLit? 32 ``VDec.IR.Val.i32 ``eq_i32_of_eq ``bv32_or_lit ``HOr.hOr (· ||| ·) (un32 v0) (un32 v1)
  | (``VDec.IR.PureOp.zext32to64, #[]) =>
    let some v0 := vals[0]? | return none
    let a := un32 v0
    let some an := getBvLitFast? 32 a | return none
    let c := mkBvFast 64 an
    return some (mkI64 c, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) (mkZext 32 64 a) c
      (Lean.mkApp3 (Lean.mkConst ``bv_zext32_lit) a c mkTrueReflFast))
  | (``VDec.IR.PureOp.addFlags64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.flags)
      (Lean.mkApp3 (Lean.mkConst ``AtomSep.addPState) (Lean.mkNatLit 64) (un64 v0) (un64 v1)))
  | (``VDec.IR.PureOp.subFlags64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (Lean.mkApp (Lean.mkConst ``VDec.IR.Val.flags)
      (Lean.mkApp3 (Lean.mkConst ``AtomSep.subPState) (Lean.mkNatLit 64) (un64 v0) (un64 v1)))
  | _ => return none

private meta def tryFastPureVal? (symAddr allocaBase op argIdxs env : Lean.Expr)
    (envArr : Array Lean.Expr) (idxs : List Nat) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if let some r ← tryAllocaAddr? symAddr allocaBase op argIdxs env then return some r
  let mut vals : Array Lean.Expr := #[]
  for i in idxs do
    let some v := envArr[i]? | return none
    vals := vals.push v
  let valTy := Lean.mkConst ``VDec.IR.Val
  let po := op.cleanupAnnotations
  let un64 := unVal ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  let un32 := unVal ``VDec.IR.Val.i32 ``VDec.IR.Val.as32
  let unFl := unVal ``VDec.IR.Val.flags ``VDec.IR.Val.asFlags
  let retRefl (v : Lean.Expr) := pure (some (v, mkReflFast valTy v))
  if let some r ← tryFoldPureLit? po vals then return some r
  if let some e ← evalCommonAlu64? po vals then return ← retRefl (mkI64 e)
  match po.getAppFnArgs with
  | (``VDec.IR.PureOp.add64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    let a := un64 v0; let b := un64 v1
    if getBvLitFast? 64 b == some 0 then
      return some (mkI64 a, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq)
        (← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]) a (Lean.mkApp (Lean.mkConst ``bv64_add_zero_r) a))
    if getBvLitFast? 64 a == some 0 then
      return some (mkI64 b, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq)
        (← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]) b (Lean.mkApp (Lean.mkConst ``bv64_zero_add_l) b))
    if let some (addr, hFold) := foldAddConst64? a b then
      return some (mkI64 addr, Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq)
        (← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]) addr hFold)
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HAdd.hAdd #[a, b]))
  | (``VDec.IR.PureOp.and64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HAnd.hAnd #[un64 v0, un64 v1]))
  | (``VDec.IR.PureOp.or64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI64 (← Lean.Meta.mkAppM ``HOr.hOr #[un64 v0, un64 v1]))
  | (``VDec.IR.PureOp.add32, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HAdd.hAdd #[un32 v0, un32 v1]))
  | (``VDec.IR.PureOp.sub32, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HSub.hSub #[un32 v0, un32 v1]))
  | (``VDec.IR.PureOp.and32, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HAnd.hAnd #[un32 v0, un32 v1]))
  | (``VDec.IR.PureOp.or32, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HOr.hOr #[un32 v0, un32 v1]))
  | (``VDec.IR.PureOp.xor32, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HXor.hXor #[un32 v0, un32 v1]))
  | (``VDec.IR.PureOp.shl32Imm, #[nE]) =>
    let (some v0, some n) := (vals[0]?, getNatLitFast? nE) | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HShiftLeft.hShiftLeft #[un32 v0, Lean.mkNatLit (n % 32)]))
  | (``VDec.IR.PureOp.lsr32Imm, #[nE]) =>
    let (some v0, some n) := (vals[0]?, getNatLitFast? nE) | return none
    retRefl (mkI32 (← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[un32 v0, Lean.mkNatLit (n % 32)]))
  | (``VDec.IR.PureOp.ubfm64, #[immr, imms]) =>
    let some v0 := vals[0]? | return none
    retRefl (mkI64 (Lean.mkAppN (Lean.mkConst ``Arm64.evalBitfield)
      #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.BitfieldOp.UBFM,
        mkBvFast 64 0, un64 v0, immr, imms]))
  | (``VDec.IR.PureOp.bfm32, #[immr, imms]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return none
    retRefl (mkI32 (mkTrunc 64 32 (Lean.mkAppN (Lean.mkConst ``Arm64.evalBitfield)
      #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.BitfieldOp.BFM,
        mkZext 32 64 (un32 v0), mkZext 32 64 (un32 v1), immr, imms])))
  | (``VDec.IR.PureOp.zext32to64, #[]) =>
    let some v0 := vals[0]? | return none
    retRefl (mkI64 (mkZext 32 64 (un32 v0)))
  | (``VDec.IR.PureOp.trunc64to32, #[]) =>
    let some v0 := vals[0]? | return none
    retRefl (mkI32 (mkTrunc 64 32 (un64 v0)))
  | (``VDec.IR.PureOp.zext8to32, #[]) =>
    let some v0 := vals[0]? | return none
    retRefl (mkI32 (mkZext 8 32 (mkTrunc 32 8 (un32 v0))))
  | (``VDec.IR.PureOp.csel32, #[cond]) =>
    let (some v0, some v1, some v2) := (vals[0]?, vals[1]?, vals[2]?) | return none
    retRefl (mkI32 (mkCondIte (bvTy 32) cond (unFl v2) (un32 v0) (un32 v1)))
  | _ => return none

private meta def reduceSinglePureVal (symAddr allocaBase op argIdxs env : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) := do
  if let some r ← tryAllocaAddr? symAddr allocaBase op argIdxs env then return r
  let argListE ← match ← evalNatList? argIdxs, ← listElems? env with
    | some idxs, some envArr =>
      match idxs.mapM (fun i => envArr[i]?) with
      | some vs => pure (mkValList vs)
      | none => pure (Lean.mkApp2 (Lean.mkConst ``VDec.IR.envGetList) env argIdxs)
    | _, _ => pure (Lean.mkApp2 (Lean.mkConst ``VDec.IR.envGetList) env argIdxs)
  let raw := Lean.mkApp4 (Lean.mkConst ``VDec.IR.evalPureOp) symAddr allocaBase op argListE
  let mut thms : Lean.Meta.SimpTheorems := {}
  for c in #[``VDec.IR.evalPureOp, ``VDec.IR.envGetList, ``VDec.IR.envGet,
      ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.asFlags, ``VDec.IR.Val.as128,
      ``List.map, ``List.getD, ``Option.getD] do
    if (← Lean.getEnv).contains c then thms ← thms.addDeclToUnfold c
  for c in #[``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
      ``BitVec.zero_or, ``BitVec.or_zero, ``BitVec.add_zero, ``BitVec.zero_add,
      ``bv32_zero_add_one] do
    if (← Lean.getEnv).contains c then thms ← thms.addConst c
  let sctx ← Lean.Meta.Simp.mkContext
    (config := { zeta := false, zetaDelta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms])
  let (res, _) ← Lean.Meta.simp raw sctx
  let proof ← match res.proof? with | some p => pure p | none => Lean.Meta.mkEqRefl raw
  if let (``VDec.IR.Val.i64, #[sumE]) := res.expr.cleanupAnnotations.getAppFnArgs then
    if let (``HAdd.hAdd, #[_, _, _, _, lhs, c2]) := sumE.cleanupAnnotations.getAppFnArgs then
      if let some (newAddr, hFold) := foldAddConst64? lhs c2 then
        let newRes := Lean.mkApp (Lean.mkConst ``VDec.IR.Val.i64) newAddr
        let hVal := Lean.mkAppN (Lean.mkConst ``congrArg [1, 1])
          #[bvTy 64, Lean.mkConst ``VDec.IR.Val, sumE, newAddr, Lean.mkConst ``VDec.IR.Val.i64, hFold]
        return (newRes, ← Lean.Meta.mkEqTrans proof hVal)
  return (res.expr, proof)

private meta def isTrivialOrAddrPureOp (op : Lean.Expr) (argVals : Array Lean.Expr) : Bool :=
  match op.getAppFn.constName? with
  | some ``VDec.IR.PureOp.const64 | some ``VDec.IR.PureOp.const32 | some ``VDec.IR.PureOp.const128
  | some ``VDec.IR.PureOp.allocaAddr | some ``VDec.IR.PureOp.symAddr
  | some ``VDec.IR.PureOp.addFlags64 | some ``VDec.IR.PureOp.subFlags64
  | some ``VDec.IR.PureOp.addFlags32 | some ``VDec.IR.PureOp.subFlags32
  | some ``VDec.IR.PureOp.zext32to64 | some ``VDec.IR.PureOp.trunc64to32 => true
  | some ``VDec.IR.PureOp.add64 =>
    argVals.any fun v => match v.cleanupAnnotations.getAppFnArgs with
      | (``VDec.IR.Val.i64, #[x]) =>
        let xc := x.cleanupAnnotations
        xc.isAppOf ``BitVec.ofNat || xc.isAppOf ``OfNat.ofNat
      | _ => false
  | some ``VDec.IR.PureOp.or64 =>
    argVals.any fun v => match v.cleanupAnnotations.getAppFnArgs with
      | (``VDec.IR.Val.i64, #[x]) => getBvLitFast? 64 x == some 0
      | _ => false
  | _ => false

private meta def isCarryPureOp (op : Lean.Expr) : Bool :=
  match op.getAppFn.constName? with
  | some ``VDec.IR.PureOp.adc64 | some ``VDec.IR.PureOp.csinc64 | some ``VDec.IR.PureOp.extr64
  | some ``VDec.IR.PureOp.umaddl | some ``VDec.IR.PureOp.madd64 => true
  | _ => false

private meta def countUsesInTerm (K : Lean.Expr) (depth : Nat) : Lean.MetaM Nat := do
  let K := K.cleanupAnnotations
  let K ← if K.isLambda then pure K else Lean.Meta.whnf K
  let .lam _ _ body _ := K | return 0
  let (``VDec.V2.wpTermG, #[_, _, _, _, _, _, term, _, _, _, _]) := body.cleanupAnnotations.getAppFnArgs
    | return 0
  let termC := term.cleanupAnnotations
  let term ← match termC.getAppFnArgs with
    | (``VDec.IR.Term.jump, _) | (``VDec.IR.Term.tailCall, _)
    | (``VDec.IR.Term.ret, _) | (``VDec.IR.Term.condBr, _) => pure termC
    | _ => Lean.Meta.whnf term
  let mut uses : Nat := 0
  let argLists : Array Lean.Expr := match term.getAppFnArgs with
    | (``VDec.IR.Term.jump, #[_, a]) | (``VDec.IR.Term.tailCall, #[_, a])
    | (``VDec.IR.Term.ret, #[a]) => #[a]
    | (``VDec.IR.Term.condBr, #[_, _, tA, _, fA]) => #[tA, fA]
    | _ => #[]
  for aE in argLists do
    if let some idxs ← evalNatList? aE then
      for i in idxs do if i == depth then uses := uses + 2
  return uses

private meta def countUsesInOps (ops K : Lean.Expr) : Lean.MetaM Nat := do
  let mut cur := ops; let mut depth : Nat := 0; let mut uses : Nat := 0
  while true do
    let curC := cur.cleanupAnnotations
    cur ← match curC.getAppFnArgs with
      | (``List.nil, _) | (``List.cons, _) => pure curC | _ => Lean.Meta.whnf cur
    match cur.getAppFnArgs with
    | (``List.nil, _) => break
    | (``List.cons, #[_, op, tl]) =>
      let opC := op.cleanupAnnotations
      let op ← match opC.getAppFnArgs with
        | (``VDec.IR.Op.pure, _) | (``VDec.IR.Op.load, _) | (``VDec.IR.Op.loadD, _)
        | (``VDec.IR.Op.loadQ, _) | (``VDec.IR.Op.loadPair64, _) | (``VDec.IR.Op.loadPairQ, _)
        | (``VDec.IR.Op.store, _) | (``VDec.IR.Op.storeD, _) | (``VDec.IR.Op.storeQ, _)
        | (``VDec.IR.Op.storePair64, _) | (``VDec.IR.Op.storePairQ, _) | (``VDec.IR.Op.call, _) => pure opC
        | _ => Lean.Meta.whnf op
      let mut pushed : Nat := 0
      match op.getAppFnArgs with
      | (``VDec.IR.Op.pure, #[_, argIdxs]) =>
        if let some idxs ← evalNatList? argIdxs then
          for i in idxs do if i == depth then uses := uses + 1
        pushed := 1
      | (``VDec.IR.Op.load, #[_, _, _, a]) | (``VDec.IR.Op.loadD, #[a]) | (``VDec.IR.Op.loadQ, #[a]) =>
        if (← evalNatFast? a) == some depth then uses := uses + 1
        pushed := 1
      | (``VDec.IR.Op.loadPair64, #[a]) | (``VDec.IR.Op.loadPairQ, #[a]) =>
        if (← evalNatFast? a) == some depth then uses := uses + 1
        pushed := 2
      | (``VDec.IR.Op.store, #[_, a, v]) | (``VDec.IR.Op.storeD, #[a, v]) | (``VDec.IR.Op.storeQ, #[a, v]) =>
        for x in #[a, v] do if (← evalNatFast? x) == some depth then uses := uses + 1
      | (``VDec.IR.Op.storePair64, #[a, v1, v2]) | (``VDec.IR.Op.storePairQ, #[a, v1, v2]) =>
        for x in #[a, v1, v2] do if (← evalNatFast? x) == some depth then uses := uses + 1
      | (``VDec.IR.Op.call, #[_, argIdxs, rc, vrc]) =>
        if let some idxs ← evalNatList? argIdxs then
          for i in idxs do if i == depth then uses := uses + 1
        pushed := (← evalNatFast? rc).getD 0 + (← evalNatFast? vrc).getD 0
      | _ => uses := uses + 2
      depth := depth + pushed; cur := tl
    | _ => uses := uses + 2; break
  return uses + (← countUsesInTerm K depth)

private meta def freshDagNames : Lean.MetaM (Lean.Name × Lean.Name) := do
  let lctx ← Lean.getLCtx; let mut idx : Nat := 0
  while lctx.findFromUserName? (Lean.Name.mkSimple s!"d{idx}") |>.isSome do idx := idx + 1
  return (Lean.Name.mkSimple s!"d{idx}", Lean.Name.mkSimple s!"hd{idx}")

private meta def stepPureDagCore (g : Lean.MVarId) (Δp Δs arch onExit cfg allocaBase op argIdxs rest env K : Lean.Expr)
    (envArr : Array Lean.Expr) (idxs : List Nat) (fastPure : Bool) : Lean.MetaM (List Lean.MVarId) := do
  let opC := op.cleanupAnnotations
  let argVals := idxs.toArray.map fun i => envArr.getD i (Lean.mkConst ``VDec.IR.Val.i64)
  let symAddr := Lean.mkApp3 (Lean.mkConst ``VDec.V2.V2Arch.symAddr) (Lean.mkConst ``AtomSep.SepProp) arch cfg
  let (reduced, hEq) ←
    if fastPure then
      match ← tryFastPureVal? symAddr allocaBase opC argIdxs env envArr idxs with
      | some r => pure r
      | none => reduceSinglePureVal symAddr allocaBase opC argIdxs env
    else reduceSinglePureVal symAddr allocaBase opC argIdxs env
  let trivial := isTrivialOrAddrPureOp opC argVals
  let uses ← if trivial then pure 0 else countUsesInOps rest K
  let mkWp := mkWpOpsConsEnt arch onExit cfg allocaBase rest env K Δp Δs
  if !trivial && (uses >= 2 || isCarryPureOp opC) then
    let (vNm, hvNm) ← freshDagNames
    let bindOne (w : Nat) (ctor lem : Lean.Name) (e : Lean.Expr) : Lean.MetaM (List Lean.MVarId) := do
      let bTy := bvTy w
      let subTy ← Lean.Meta.withLocalDeclD vNm bTy fun v =>
        Lean.Meta.withLocalDeclD hvNm (Lean.mkApp3 (Lean.mkConst ``Eq [1]) bTy v e) fun hv =>
          Lean.Meta.mkForallFVars #[v, hv] (mkWp (Lean.mkApp (Lean.mkConst ctor) v))
      let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (Lean.mkAppN (Lean.mkConst lem)
        #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, e, hEq, sub])
      let (_, sub') ← sub.mvarId!.introN 2 [vNm, hvNm]
      return [sub']
    match reduced.cleanupAnnotations.getAppFnArgs with
    | (``VDec.IR.Val.i64, #[e]) => return ← bindOne 64 ``VDec.IR.Val.i64 ``wpOps_pure_bind64 e
    | (``VDec.IR.Val.i32, #[e]) => return ← bindOne 32 ``VDec.IR.Val.i32 ``wpOps_pure_bind32 e
    | _ => pure ()
  let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkWp reduced)
  g.assign (Lean.mkAppN (Lean.mkConst ``wpOps_pure_val)
    #[onExit, cfg, allocaBase, op, argIdxs, rest, env, K, Δp, Δs, reduced, hEq, sub])
  return [sub.mvarId!]

/-- Step one IR op, binding multi-use pure 64/32-bit results behind opaque local FVars `(d, hd)`. -/
elab "wp_step_dag" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let nextGoals? : Option (List Lean.MVarId) ← g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? ty | return none
    let Q ← Lean.Meta.whnfR Q
    let (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) := Q.getAppFnArgs | return none
    if !arch.isConstOf ``VDec.V2.arm64V2Arch then return none
    let (``List.cons, #[_, hd, rest]) := (← Lean.Meta.whnf ops).getAppFnArgs | return none
    let (``VDec.IR.Op.pure, #[op, argIdxs]) := (← Lean.Meta.whnf hd).getAppFnArgs | return none
    let op ← Lean.Meta.whnf op
    let envArr := (← listElems? env).getD #[]
    let idxs := (← evalNatList? argIdxs).getD []
    return some (← stepPureDagCore g Δp Δs arch onExit cfg allocaBase op argIdxs rest env K envArr idxs false)
  match nextGoals? with
  | some gs => Lean.Elab.Tactic.replaceMainGoal gs
  | none => Lean.Elab.Tactic.evalTactic (← `(tactic| wp_step))

/-- Repeatedly run `wp_step_dag` until hitting a call or block terminator. -/
elab "wp_steps_dag" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| repeat wp_step_dag))

/-- Enter a `wpBlockG` goal directly into `wpOpsG` for named `BasicBlock` constant `blkId`. -/
elab "v2_enter_blk " blkId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? (← Lean.instantiateMVars (← g.getType))
    | throwError "v2_enter_blk: expected EnvsEntails goal"
  let (``VDec.V2.wpBlockG, #[_, arch, onExit, cfg, fn, allocaBase, post, bid, args, tailPost]) :=
    (← Lean.Meta.whnfR Q).getAppFnArgs | throwError "v2_enter_blk: expected wpBlockG goal"
  if !arch.isConstOf ``VDec.V2.arm64V2Arch then throwError "v2_enter_blk: expected arm64V2Arch"
  let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``VDec.IR.Val)
  let envE := mkValList (flattenValList args).reverse
  let blkNm ← Lean.resolveGlobalConstNoOverload blkId
  let blkConst := Lean.mkConst blkNm
  let some blkRaw := (← Lean.getConstInfo blkNm).value? | throwError "v2_enter_blk: {blkNm} has no value"
  let (_, blkArgs) := (unfoldLetsFast blkRaw).getAppFnArgs
  let (some bOps, some bTerm) := (blkArgs[1]?, blkArgs[2]?) | throwError "v2_enter_blk: malformed block {blkNm}"
  let onJ ← Lean.Meta.withLocalDeclD `nextBid (Lean.mkConst ``VDec.IR.BlockId) fun nextBid =>
    Lean.Meta.withLocalDeclD `nextArgs listValTy fun nextArgs =>
      Lean.Meta.mkLambdaFVars #[nextBid, nextArgs]
        (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpBlock) #[onExit, cfg, fn, allocaBase, post, nextBid, nextArgs, tailPost])
  let K ← Lean.Meta.withLocalDeclD `env' listValTy fun env' =>
    Lean.Meta.mkLambdaFVars #[env']
      (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpTermG)
        #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, onJ, post, bTerm, env',
          Lean.mkApp (Lean.mkConst ``VDec.IR.IRFn.allocas) fn, allocaBase, tailPost])
  let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkArchEnt arch Δp Δs (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG)
    #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, allocaBase, bOps, envE, K]))
  let hb := mkReflFast (Lean.mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``VDec.IR.BasicBlock))
    (Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``VDec.IR.BasicBlock) blkConst)
  g.assign (Lean.mkAppN (Lean.mkConst ``wpBlock_enter_env)
    #[onExit, cfg, fn, allocaBase, post, tailPost, bid, args, envE, blkConst, Δp, Δs, hb, mkReflFast listValTy envE, sub])
  Lean.Elab.Tactic.setGoals [sub.mvarId!]

/-- Close an empty `wpOpsG []` followed by `.jump nextBid argIdxs` into `wpBlockG`. -/
elab "v2_jump_fast" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? (← Lean.instantiateMVars (← g.getType))
    | throwError "v2_jump_fast: expected EnvsEntails goal"
  let (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) := (← Lean.Meta.whnfR Q).getAppFnArgs
    | throwError "v2_jump_fast: expected wpOpsG goal"
  if !(ops.cleanupAnnotations.isAppOfArity ``List.nil 1) then throwError "v2_jump_fast: expected empty ops list"
  let .lam _ _ kBody _ := K.cleanupAnnotations | throwError "v2_jump_fast: expected lambda continuation"
  let (``VDec.V2.wpTermG, #[_, _, _, _, onJ, post, term, _, _, _, tailPost]) := kBody.getAppFnArgs
    | throwError "v2_jump_fast: expected wpTermG"
  let (``VDec.IR.Term.jump, #[nextBid, argIdxs]) := term.cleanupAnnotations.getAppFnArgs
    | throwError "v2_jump_fast: expected Term.jump"
  let .lam _ _ (.lam _ _ jBody _) _ := onJ.cleanupAnnotations | throwError "v2_jump_fast: expected wpBlock lambda"
  let fn := match jBody.cleanupAnnotations.getAppFnArgs with
    | (``VDec.V2.wpBlock, #[_, _, fn, _, _, _, _, _])
    | (``VDec.V2.wpBlockG, #[_, _, _, _, fn, _, _, _, _, _]) => fn
    | _ => jBody
  let some idxs := getNatListFast? argIdxs | throwError "v2_jump_fast: non-literal jump arg indices"
  let envArr := (flattenValList env).toArray
  let some nextVals := idxs.mapM (fun i => envArr[i]?) | throwError "v2_jump_fast: jump arg index out of bounds"
  let nextArgs := mkValList nextVals
  let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``VDec.IR.Val)
  let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkArchEnt arch Δp Δs (Lean.mkAppN (Lean.mkConst ``VDec.V2.wpBlockG)
    #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, fn, allocaBase, post, nextBid, nextArgs, tailPost]))
  g.assign (Lean.mkAppN (Lean.mkConst ``wpOps_jump_env)
    #[onExit, cfg, fn, allocaBase, post, tailPost, nextBid, argIdxs, env, nextArgs, Δp, Δs,
      mkReflFast listValTy nextArgs, sub])
  Lean.Elab.Tactic.setGoals [sub.mvarId!]

private meta def stepBindPureOneV2 (bTag idx : Nat) : Lean.Elab.Tactic.TacticM Bool :=
  Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? (← Lean.instantiateMVars (← g.getType)) | return false
  let (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) := (← Lean.Meta.whnfR Q).getAppFnArgs
    | return false
  if !arch.isConstOf ``VDec.V2.arm64V2Arch then return false
  let (``List.cons, #[_, hd, rest]) := ops.cleanupAnnotations.getAppFnArgs | return false
  let (``VDec.IR.Op.pure, #[poRaw, argsE]) := hd.cleanupAnnotations.getAppFnArgs | return false
  let po := poRaw.cleanupAnnotations
  let some idxs := getNatListFast? argsE | return false
  let envArr := (flattenValList env).toArray
  let some valsL := idxs.mapM (fun i => envArr[i]?) | return false
  let vals := valsL.toArray
  let valTy := Lean.mkConst ``VDec.IR.Val; let b64 := bvTy 64
  let mkEnt := mkWpOpsConsEnt arch onExit cfg allocaBase rest env K Δp Δs
  let finishVal (v heq : Lean.Expr) : Lean.Elab.Tactic.TacticM Bool := do
    let next ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt v)
    g.assign (Lean.mkAppN (Lean.mkConst ``wpOps_pure_val)
      #[onExit, cfg, allocaBase, po, argsE, rest, env, K, Δp, Δs, v, heq, next])
    Lean.Elab.Tactic.setGoals [next.mvarId!]; return true
  let finishBind64 (rhs heq : Lean.Expr) : Lean.Elab.Tactic.TacticM Bool := do
    let vNm := Lean.Name.mkSimple s!"v{bTag}_{idx}"; let hvNm := Lean.Name.mkSimple s!"hv{bTag}_{idx}"
    let nextTy ← Lean.Meta.withLocalDeclD vNm b64 fun v =>
      Lean.Meta.withLocalDeclD hvNm (Lean.mkApp3 (Lean.mkConst ``Eq [1]) b64 v rhs) fun hv =>
        Lean.Meta.mkForallFVars #[v, hv] (mkEnt (mkI64 v))
    let next ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar nextTy
    g.assign (Lean.mkAppN (Lean.mkConst ``wpOps_pure_bind64)
      #[onExit, cfg, allocaBase, po, argsE, rest, env, K, Δp, Δs, rhs, heq, next])
    let (_, g') ← next.mvarId!.introN 2 [vNm, hvNm]
    Lean.Elab.Tactic.setGoals [g']; return true
  let un64 := unVal ``VDec.IR.Val.i64 ``VDec.IR.Val.as64
  if let some (v, heq) ← tryFoldPureLit? po vals then return ← finishVal v heq
  match po.getAppFnArgs with
  | (``VDec.IR.PureOp.and64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    let rhs ← Lean.Meta.mkAppM ``HAnd.hAnd #[un64 v0, un64 v1]
    finishBind64 rhs (mkReflFast valTy (mkI64 rhs))
  | (``VDec.IR.PureOp.or64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    let rhs ← Lean.Meta.mkAppM ``HOr.hOr #[un64 v0, un64 v1]
    finishBind64 rhs (mkReflFast valTy (mkI64 rhs))
  | (``VDec.IR.PureOp.ubfm64, #[a0, a1]) =>
    if getNatLitFast? a0 != some 20 || getNatLitFast? a1 != some 51 then return false
    let some v0 := vals[0]? | return false
    let x := un64 v0
    let lhs := Lean.mkAppN (Lean.mkConst ``Arm64.evalBitfield)
      #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.BitfieldOp.UBFM,
        mkBvFast 64 0, x, Lean.mkNatLit 20, Lean.mkNatLit 51]
    let rhs ← Lean.Meta.mkAppM ``HAnd.hAnd
      #[← Lean.Meta.mkAppM ``HShiftRight.hShiftRight #[x, Lean.mkNatLit 20], mkBvFast 64 0xffffffff]
    finishBind64 rhs (Lean.mkApp3 (Lean.mkConst ``eq_i64_of_eq) lhs rhs (Lean.mkApp (Lean.mkConst ``ubfm64_20_51_eq) x))
  | (``VDec.IR.PureOp.add64, #[]) =>
    let (some v0, some v1) := (vals[0]?, vals[1]?) | return false
    let rhs ← Lean.Meta.mkAppM ``HAdd.hAdd #[un64 v0, un64 v1]
    if let some bn := getBvLitFast? 64 (un64 v1) then
      if bn < 256 then return ← finishVal (mkI64 rhs) (mkReflFast valTy (mkI64 rhs))
    finishBind64 rhs (mkReflFast valTy (mkI64 rhs))
  | _ =>
    let some rhs ← evalCommonAlu64? po vals | return false
    finishBind64 rhs (mkReflFast valTy (mkI64 rhs))

/-- Repeatedly bind pure arithmetic ops behind named FVars `v{bTag}_{idx}` / `hv{bTag}_{idx}`. -/
elab "v2_bind_pure " bTag:num startIdx:num : tactic => do
  let mut idx := startIdx.getNat; let b := bTag.getNat
  for _ in [0:400] do
    if !(← stepBindPureOneV2 b idx) then break
    idx := idx + 1

/-- Rename the first spatial `ptsTo addr _ _` hypothesis matching `addr` to `newName`. -/
elab "v2_name_ptsTo " addrStx:term " as " newName:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (ctx, Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntailsCtx? (← Lean.instantiateMVars (← g.getType))
    | throwError "v2_name_ptsTo: expected EnvsEntails goal"
  let addr ← Lean.Elab.Tactic.elabTerm addrStx (some (bvTy 64))
  let some (_, p, Δs', hpull) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
      let some (a, _, _) := ctx.isPtsTo? p | return false
      Lean.Meta.isDefEq a addr) | throwError "v2_name_ptsTo: no spatial ptsTo matching {addr}"
  let prf := ctx.mkApp ``AtomSep.IPM.EnvsEntails.elim_spatial_entails
    #[Lean.mkStrLit newName.getId.toString, Δp, Δs, Δs', p, p, Q, hpull, ctx.mkEntailsRefl p]
  let [g'] ← g.apply prf | throwError "v2_name_ptsTo: apply failed"
  Lean.Elab.Tactic.replaceMainGoal [← AtomSep.IPM.Engine.normIpmGoal g']

/-- Feed spatial hypothesis `h : ptsTo addr .full (Arm64.leBytes{64,32} v)` into `∃ₛ x, ptsTo ... ∗ K x`. -/
elab "v2_feed_le " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (ctx, Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntailsCtx? (← Lean.instantiateMVars (← g.getType))
    | throwError "v2_feed_le: expected EnvsEntails goal"
  let hName := h.getId.toString
  let some (p, Δs', hpull) ← AtomSep.IPM.Engine.pullEnvName? Δs hName
    | throwError "v2_feed_le: hyp {hName} not found"
  let some (addr, _, bs) := ctx.isPtsTo? p | throwError "v2_feed_le: expected ptsTo"
  let (α, enc, v) ← match bs.cleanupAnnotations.getAppFnArgs with
    | (``Arm64.leBytes64, #[x]) => pure (bvTy 64, Lean.mkConst ``Arm64.leBytes64, x)
    | (``Arm64.leBytes32, #[x]) => pure (bvTy 32, Lean.mkConst ``Arm64.leBytes32, x)
    | _ => throwError "v2_feed_le: expected leBytes64/leBytes32, got {bs}"
  let (``AtomSep.sepExists, #[_, body]) := (← Lean.Meta.whnfR Q).getAppFnArgs
    | throwError "v2_feed_le: expected sepExists goal"
  let .lam xNm xTy (.app (.app _ _) kBody) xBi := body.cleanupAnnotations
    | throwError "v2_feed_le: expected sepExists (ptsTo ∗ K)"
  let g1Ty := Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
    #[Lean.mkConst ``AtomSep.SepProp, ctx.inst, Δp, Δs', kBody.instantiate1 v]
  let g1 ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar g1Ty
  g.assign (Lean.mkAppN (Lean.mkConst ``sepExists_feed_env)
    #[Δp, Δs, Δs', addr, α, enc, v, Lean.Expr.lam xNm xTy kBody xBi, hpull, g1])
  Lean.Elab.Tactic.replaceMainGoal [← AtomSep.IPM.Engine.normIpmGoal g1.mvarId!]

private meta def addrParts (e : Lean.Expr) : Lean.Expr × Nat :=
  let ec := e.cleanupAnnotations
  match ec.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, base, off]) =>
    match getBvLitFast? 64 off with | some n => (base.cleanupAnnotations, n) | none => (ec, 0)
  | _ => (ec, 0)

private meta def addrsEqFast? (a b : Lean.Expr) : Lean.MetaM Bool := do
  if a == b then return true
  let (ba, oa) := addrParts a; let (bb, ob) := addrParts b
  if ba == bb then
    if oa != ob then return false
    if oa == 0 then return true
    return ← Lean.Meta.isDefEq a b
  let lctx ← Lean.getLCtx
  let isPlainFVar (e : Lean.Expr) : Bool :=
    match e with | .fvar fid => !(lctx.find? fid).any (·.isLet) | _ => false
  if isPlainFVar ba && isPlainFVar bb then return false
  if (ba.isApp && isPlainFVar bb && isPlainFVar ba.getAppFn) ||
     (bb.isApp && isPlainFVar ba && isPlainFVar bb.getAppFn) then return false
  Lean.Meta.isDefEq a b

private meta def tryFlatPairStep? (g : Lean.MVarId) : Lean.MetaM (Option (List Lean.MVarId)) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← AtomSep.IPM.Engine.parseEnvsEntailsCtx? (← Lean.instantiateMVars (← g.getType))
    | return none
  let (``VDec.V2.wpOpsG, #[_, arch, onExit, cfg, allocaBase, ops, env, K]) := (← Lean.Meta.whnfR Q).getAppFnArgs
    | return none
  if !arch.isConstOf ``VDec.V2.arm64V2Arch then return none
  let (``List.cons, #[_, hd, rest]) := ops.cleanupAnnotations.getAppFnArgs | return none
  let envArr := (flattenValList env).toArray
  let b64 := bvTy 64; let b128 := bvTy 128; let valTy := Lean.mkConst ``VDec.IR.Val
  let envGetCtor? (ctor : Lean.Name) (idxE : Lean.Expr) : Option Lean.Expr := do
    let v ← envArr[← getNatLitFast? idxE]?
    match v.cleanupAnnotations.getAppFnArgs with
    | (nm, #[x]) => if nm == ctor then some x else none
    | _ => none
  let envGet64? := envGetCtor? ``VDec.IR.Val.i64
  let envGet128? := envGetCtor? ``VDec.IR.Val.v128
  let isPtsToByte? (addr p : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
    let some (a, dq, bs) := ctx.isPtsTo? p | return none
    let (``List.cons, #[_, b, tl]) := bs.cleanupAnnotations.getAppFnArgs | return none
    if !tl.cleanupAnnotations.isAppOfArity ``List.nil 1 then return none
    if !(← addrsEqFast? a addr) then return none
    return some (dq, b)
  let isPtsToLe? (leFn : Lean.Name) (addr p : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
    let some (a, dq, bs) := ctx.isPtsTo? p | return none
    let (nm, #[v]) := bs.cleanupAnnotations.getAppFnArgs | return none
    if nm != leFn then return none
    if !(← addrsEqFast? a addr) then return none
    return some (dq, v)
  let isUninitLen? (addr : Lean.Expr) (n : Nat) (p : Lean.Expr) : Lean.MetaM Bool := do
    let some (a, len) := ctx.isPtsToUninit? p | return false
    if !(← addrsEqFast? a addr) then return false
    match getNatLitFast? len with
    | some k => return k == n
    | none => Lean.Meta.isDefEq len (Lean.mkNatLit n)
  let isFullDq? (dq : Lean.Expr) : Lean.MetaM Bool :=
    if dq.cleanupAnnotations.isConstOf ``Dfrac.full then pure true else Lean.Meta.isDefEq dq (Lean.mkConst ``Dfrac.full)
  let mkNextWp (newEnv : Lean.Expr) := Lean.mkAppN (Lean.mkConst ``VDec.V2.wpOpsG)
    #[Lean.mkConst ``AtomSep.SepProp, arch, onExit, cfg, allocaBase, rest, newEnv, K]
  let mkEnt (Δs' newQ : Lean.Expr) := Lean.mkAppN (Lean.mkConst ``AtomSep.IPM.EnvsEntails)
    #[Lean.mkConst ``AtomSep.SepProp, ctx.inst, Δp, Δs', newQ]
  let mkNode1 (Δs' : Lean.Expr) (n1 : String) (r1 : Lean.Expr) :=
    let leaf := Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.leaf) (Lean.mkConst ``AtomSep.SepProp) (Lean.mkStrLit n1) r1
    if Δs'.cleanupAnnotations.isAppOf ``AtomSep.IPM.Env.empty then leaf
    else Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.Env.node) (Lean.mkConst ``AtomSep.SepProp) Δs' leaf
  let finish1 (n1 : String) (rem1 p1 r1 hpull1 hstep newEnv : Lean.Expr) : Lean.MetaM (Option (List Lean.MVarId)) := do
    let newK := mkNextWp newEnv
    let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 rem1 n1 r1) newK)
    g.assign (ctx.mkApp ``VDec.V2.ipm_step_spatialG
      #[Lean.mkStrLit n1, Δp, Δs, rem1, p1, r1, newK, Q, hpull1, hstep, sub])
    return some [sub.mvarId!]
  let finish2 (n1 n2 : String) (rem1 rem2 p1 p2 r1 r2 hpull1 hpull2 hstep newEnv : Lean.Expr) :
      Lean.MetaM (Option (List Lean.MVarId)) := do
    let newK := mkNextWp newEnv
    let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 (mkNode1 rem2 n1 r1) n2 r2) newK)
    g.assign (ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
      #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, newK, Q, hpull1, hpull2, hstep, sub])
    return some [sub.mvarId!]
  let finishSplit2 (hName : String) (rem p r1 r2 hpull hstep : Lean.Expr) : Lean.MetaM (Option (List Lean.MVarId)) := do
    let n1 := hName ++ "_0"; let n2 := hName ++ "_1"; let newK := mkNextWp env
    let sub ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (mkEnt (mkNode1 (mkNode1 rem n1 r1) n2 r2) newK)
    g.assign (Lean.mkAppN (Lean.mkConst ``ipm_step_spatial_split2G)
      #[Lean.mkStrLit n1, Lean.mkStrLit n2, Δp, Δs, rem, p, r1, r2, newK, Q, hpull, hstep, sub])
    return some [sub.mvarId!]
  let mkCons (v e : Lean.Expr) := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy v e
  let pfx := #[onExit, cfg, allocaBase, rest, env, K]
  let stepLoad1 (addrIdx : Lean.Expr) (leFn ctor lem : Lean.Name) : Lean.MetaM (Option (List Lean.MVarId)) := do
    let some addr := envGet64? addrIdx | return none
    let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
      return (← isPtsToLe? leFn addr p).isSome) | return none
    let some (dq1, v1) ← isPtsToLe? leFn addr p1 | return none
    let hstep := Lean.mkAppN (Lean.mkConst lem) (pfx ++ #[addrIdx, addr, dq1, v1, mkReflFast b64 addr])
    finish1 n1 rem1 p1 p1 hpull1 hstep (mkCons (Lean.mkApp (Lean.mkConst ctor) v1) env)
  let stepStore1 (addrIdx valIdx : Lean.Expr) (sz : Nat) (vTy : Lean.Expr)
      (leFn lUn lFull : Lean.Name) (v : Lean.Expr) : Lean.MetaM (Option (List Lean.MVarId)) := do
    let some addr := envGet64? addrIdx | return none
    let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr (Lean.mkConst ``Dfrac.full) (Lean.mkApp (Lean.mkConst leFn) v)
    let hv := mkReflFast vTy v
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr sz p) then
      let hstep := Lean.mkAppN (Lean.mkConst lUn) (pfx ++ #[addrIdx, valIdx, addr, v, mkReflFast b64 addr, hv])
      return ← finish1 n1 rem1 p1 r1 hpull1 hstep env
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
        let some (dq, _) ← isPtsToLe? leFn addr p | return false
        isFullDq? dq) then
      let some (_, old) ← isPtsToLe? leFn addr p1 | return none
      let hstep := Lean.mkAppN (Lean.mkConst lFull) (pfx ++ #[addrIdx, valIdx, addr, old, v, mkReflFast b64 addr, hv])
      return ← finish1 n1 rem1 p1 r1 hpull1 hstep env
    return none
  let stepLoadPair (addrIdx : Lean.Expr) (stride : Nat) (leFn ctor lem : Lean.Name) :
      Lean.MetaM (Option (List Lean.MVarId)) := do
    let some addr1 := envGet64? addrIdx | return none
    let (addr2, ha2) := flatAddConst64 addr1 stride
    let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
      return (← isPtsToLe? leFn addr1 p).isSome) | return none
    let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p =>
      return (← isPtsToLe? leFn addr2 p).isSome) | return none
    let (some (dq1, v1), some (dq2, v2)) := (← isPtsToLe? leFn addr1 p1, ← isPtsToLe? leFn addr2 p2) | return none
    if !(dq1 == dq2 || (← Lean.Meta.isDefEq dq1 dq2)) then return none
    let hstep := Lean.mkAppN (Lean.mkConst lem) (pfx ++ #[addrIdx, addr1, addr2, dq1, v1, v2, mkReflFast b64 addr1, ha2])
    finish2 n1 n2 rem1 rem2 p1 p2 p1 p2 hpull1 hpull2 hstep
      (mkCons (Lean.mkApp (Lean.mkConst ctor) v2) (mkCons (Lean.mkApp (Lean.mkConst ctor) v1) env))
  let stepStorePair (addrIdx val1Idx val2Idx : Lean.Expr) (stride : Nat) (vTy : Lean.Expr)
      (leFn lUnSplit lFull lUnBig : Lean.Name) (v1 v2 : Lean.Expr) : Lean.MetaM (Option (List Lean.MVarId)) := do
    let some addr1 := envGet64? addrIdx | return none
    let (addr2, ha2) := flatAddConst64 addr1 stride
    let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr1 (Lean.mkConst ``Dfrac.full) (Lean.mkApp (Lean.mkConst leFn) v1)
    let r2 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr2 (Lean.mkConst ``Dfrac.full) (Lean.mkApp (Lean.mkConst leFn) v2)
    let hv1 := mkReflFast vTy v1; let hv2 := mkReflFast vTy v2
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr1 stride p) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p => isUninitLen? addr2 stride p) then
        let hstep := Lean.mkAppN (Lean.mkConst lUnSplit)
          (pfx ++ #[addrIdx, val1Idx, val2Idx, addr1, addr2, v1, v2, mkReflFast b64 addr1, ha2, hv1, hv2])
        return ← finish2 n1 n2 rem1 rem2 p1 p2 r1 r2 hpull1 hpull2 hstep env
    if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
        let some (dq, _) ← isPtsToLe? leFn addr1 p | return false
        isFullDq? dq) then
      if let some (n2, p2, rem2, hpull2) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx rem1 (fun _ p => do
          let some (dq, _) ← isPtsToLe? leFn addr2 p | return false
          isFullDq? dq) then
        let (some (_, o1), some (_, o2)) := (← isPtsToLe? leFn addr1 p1, ← isPtsToLe? leFn addr2 p2) | return none
        let hstep := Lean.mkAppN (Lean.mkConst lFull)
          (pfx ++ #[addrIdx, val1Idx, val2Idx, addr1, addr2, o1, o2, v1, v2, mkReflFast b64 addr1, ha2, hv1, hv2])
        return ← finish2 n1 n2 rem1 rem2 p1 p2 r1 r2 hpull1 hpull2 hstep env
    if let some (hName, p, rem, hpull) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr1 (2 * stride) p) then
      let hstep := Lean.mkAppN (Lean.mkConst lUnBig)
        (pfx ++ #[addrIdx, val1Idx, val2Idx, addr1, addr2, v1, v2, mkReflFast b64 addr1, ha2, hv1, hv2])
      return ← finishSplit2 hName rem p r1 r2 hpull hstep
    return none
  match hd.cleanupAnnotations.getAppFnArgs with
  | (``VDec.IR.Op.pure, #[op, argIdxs]) =>
    return some (← stepPureDagCore g Δp Δs arch onExit cfg allocaBase op argIdxs rest env K
      envArr ((getNatListFast? argIdxs).getD []) true)
  | (``VDec.IR.Op.load, #[w, signExt, is64, addrIdx]) =>
    let wC := w.cleanupAnnotations
    if wC.isConstOf ``Arm64.MemWidth.B8 then
      let some addr := envGet64? addrIdx | return none
      let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p =>
        return (← isPtsToByte? addr p).isSome) | return none
      let some (dq1, b1) ← isPtsToByte? addr p1 | return none
      let extFn := if signExt.cleanupAnnotations.isConstOf ``Bool.true then ``BitVec.signExtend else ``BitVec.zeroExtend
      let (ctor, outW) := if is64.cleanupAnnotations.isConstOf ``Bool.true then (``VDec.IR.Val.i64, 64) else (``VDec.IR.Val.i32, 32)
      let valE := Lean.mkApp (Lean.mkConst ctor) (Lean.mkApp3 (Lean.mkConst extFn) (Lean.mkNatLit 8) (Lean.mkNatLit outW) b1)
      let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_load8_flat)
        (pfx ++ #[signExt, is64, addrIdx, addr, dq1, b1, valE, mkReflFast b64 addr, mkReflFast valTy valE])
      return ← finish1 n1 rem1 p1 p1 hpull1 hstep (mkCons valE env)
    if !(wC.isConstOf ``Arm64.MemWidth.X64 && signExt.cleanupAnnotations.isConstOf ``Bool.false &&
         is64.cleanupAnnotations.isConstOf ``Bool.true) then return none
    stepLoad1 addrIdx ``Arm64.leBytes64 ``VDec.IR.Val.i64 ``wpOps_load64_flat
  | (``VDec.IR.Op.loadQ, #[a]) => stepLoad1 a ``Arm64.leBytes128 ``VDec.IR.Val.v128 ``wpOps_loadQ_flat
  | (``VDec.IR.Op.store, #[w, addrIdx, valIdx]) =>
    let wC := w.cleanupAnnotations
    if wC.isConstOf ``Arm64.MemWidth.B8 then
      let some addr := envGet64? addrIdx | return none
      let some vi := getNatLitFast? valIdx | return none
      let some vRaw := envArr[vi]? | return none
      let b8 := bvTy 8
      let some b := (match vRaw.cleanupAnnotations.getAppFnArgs with
        | (``VDec.IR.Val.i32, #[x]) =>
          some (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 32) (Lean.mkNatLit 8) x)
        | (``VDec.IR.Val.i64, #[x]) =>
          some (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 32) (Lean.mkNatLit 8)
            (Lean.mkApp3 (Lean.mkConst ``BitVec.truncate) (Lean.mkNatLit 64) (Lean.mkNatLit 32) x))
        | _ => none) | return none
      let bs1 := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) b8 b (Lean.mkApp (Lean.mkConst ``List.nil [0]) b8)
      let r1 := Lean.mkApp3 (Lean.mkConst ``AtomSep.ptsTo) addr (Lean.mkConst ``Dfrac.full) bs1
      if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => isUninitLen? addr 1 p) then
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_store8_uninit_flat)
          (pfx ++ #[addrIdx, valIdx, addr, b, mkReflFast b64 addr, mkReflFast b8 b])
        return ← finish1 n1 rem1 p1 r1 hpull1 hstep env
      if let some (n1, p1, rem1, hpull1) ← AtomSep.IPM.Engine.pullEnvCtxBy? ctx Δs (fun _ p => do
          let some (dq, _) ← isPtsToByte? addr p | return false
          isFullDq? dq) then
        let some (_, old) ← isPtsToByte? addr p1 | return none
        let hstep := Lean.mkAppN (Lean.mkConst ``wpOps_store8_full_flat)
          (pfx ++ #[addrIdx, valIdx, addr, old, b, mkReflFast b64 addr, mkReflFast b8 b])
        return ← finish1 n1 rem1 p1 r1 hpull1 hstep env
      return none
    if !wC.isConstOf ``Arm64.MemWidth.X64 then return none
    let some v := envGet64? valIdx | return none
    stepStore1 addrIdx valIdx 8 b64 ``Arm64.leBytes64 ``wpOps_store64_uninit_flat ``wpOps_store64_full_flat v
  | (``VDec.IR.Op.storeQ, #[addrIdx, valIdx]) =>
    let some v := envGet128? valIdx | return none
    stepStore1 addrIdx valIdx 16 b128 ``Arm64.leBytes128 ``wpOps_storeQ_uninit_flat ``wpOps_storeQ_full_flat v
  | (``VDec.IR.Op.loadPair64, #[a]) => stepLoadPair a 8 ``Arm64.leBytes64 ``VDec.IR.Val.i64 ``wpOps_loadPair64_flat
  | (``VDec.IR.Op.loadPairQ, #[a]) => stepLoadPair a 16 ``Arm64.leBytes128 ``VDec.IR.Val.v128 ``wpOps_loadPairQ_flat
  | (``VDec.IR.Op.storePair64, #[a, v1i, v2i]) =>
    let (some v1, some v2) := (envGet64? v1i, envGet64? v2i) | return none
    stepStorePair a v1i v2i 8 b64 ``Arm64.leBytes64 ``wpOps_storePair64_uninit8_flat
      ``wpOps_storePair64_full_flat ``wpOps_storePair64_uninit16_flat v1 v2
  | (``VDec.IR.Op.storePairQ, #[a, v1i, v2i]) =>
    let (some v1, some v2) := (envGet128? v1i, envGet128? v2i) | return none
    stepStorePair a v1i v2i 16 b128 ``Arm64.leBytes128 ``wpOps_storePairQ_uninit16_flat
      ``wpOps_storePairQ_full_flat ``wpOps_storePairQ_uninit32_flat v1 v2
  | _ => return none

private meta def shouldStopFlat? (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  let some (_, _, Q) ← AtomSep.IPM.Engine.parseEnvsEntails? (← Lean.instantiateMVars (← g.getType)) | return true
  let (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, _, _]) := (← Lean.Meta.whnfR Q).getAppFnArgs | return true
  match ops.cleanupAnnotations.getAppFnArgs with
  | (``List.nil, #[_]) => return true
  | (``List.cons, #[_, hd, _]) => return hd.cleanupAnnotations.isAppOf ``VDec.IR.Op.call
  | _ => return false

/-- Step one IR op in O(1), stopping cleanly at `ops = []` or `.call`. -/
elab "v2_step_flat" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  if ← shouldStopFlat? g then throwError "v2_step_flat: reached empty ops list or call"
  if let some gs ← tryFlatPairStep? g then Lean.Elab.Tactic.replaceMainGoal gs
  else Lean.Elab.Tactic.evalTactic (← `(tactic| wp_step))

/-- Repeatedly run `tryFlatPairStep?` until hitting a call or empty ops list. -/
elab "v2_steps_flat" : tactic => do
  for _ in [0:1000] do
    let g ← Lean.Elab.Tactic.getMainGoal
    if ← shouldStopFlat? g then break
    if let some gs ← tryFlatPairStep? g then Lean.Elab.Tactic.replaceMainGoal gs
    else try Lean.Elab.Tactic.evalTactic (← `(tactic| wp_step)) catch _ => break

/-! ## 5. Shared 2×64-bit SIMD Pure-Evaluator Lemmas -/

private theorem mask64_128_eq : ((1#128 <<< 64) - 1#128 : BitVec 128) = 0xffffffffffffffff#128 := rfl

private theorem getLsbD_mask64_128 (k : Nat) :
    (0xffffffffffffffff#128 : BitVec 128).getLsbD k = decide (k < 64) := by
  by_cases hk : k < 64
  · have ht : ∀ i : Fin 64, (0xffffffffffffffff#128).getLsbD i.val = true := by decide
    simpa [hk] using ht ⟨k, hk⟩
  · by_cases hk128 : k < 128
    · have hf : ∀ j : Fin 64, (0xffffffffffffffff#128).getLsbD (64 + j.val) = false := by decide
      have hm0 : (0xffffffffffffffff#128).getLsbD k = false := by
        simpa [show 64 + (k - 64) = k by omega] using hf ⟨k - 64, by omega⟩
      simp [hk, hm0]
    · rw [BitVec.getLsbD_of_ge _ k (by omega)]; simp [hk]

private theorem getElem_mask64_128 (k : Nat) (hk : k < 128) :
    (0xffffffffffffffff#128)[k] = decide (k < 64) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_mask64_128]

private theorem getLsbD_append64 (hi lo : BitVec 64) (k : Nat) :
    (hi ++ lo : BitVec 128).getLsbD k = if k < 64 then lo.getLsbD k else hi.getLsbD (k - 64) := by
  change (hi ++ lo).getLsbD k = _; rw [BitVec.getLsbD_append]

private theorem getElem_append64 (hi lo : BitVec 64) (k : Nat) (hk : k < 128) :
    (hi ++ lo : BitVec 128)[k] = if h : k < 64 then lo[k] else hi[k - 64]'(by omega) := by
  rw [← BitVec.getLsbD_eq_getElem hk, getLsbD_append64]
  by_cases h : k < 64
  · simp [h]
  · simp [h, show k - 64 < 64 by omega]

private theorem getLsbD_append128 (hi lo : BitVec 128) (k : Nat) :
    (hi ++ lo : BitVec 256).getLsbD k = if k < 128 then lo.getLsbD k else hi.getLsbD (k - 128) := by
  change (hi ++ lo).getLsbD k = _; rw [BitVec.getLsbD_append]

attribute [local simp] getLsbD_mask64_128 getElem_mask64_128 getLsbD_append64 getElem_append64 getLsbD_append128

private theorem mask_lo128 (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128) &&& 0xffffffffffffffff#128 = lo.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [hk, hk64]
  · simp [hk, hk64, BitVec.getLsbD_of_ge lo k (by omega)]

private theorem mask_hi128 (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128 = hi.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [hk, hk64, show ¬(64 + k < 64) by omega, show 64 + k < 128 by omega]
  · simp [hk, hk64, BitVec.getLsbD_of_ge hi k (by omega)]

private theorem zipSimdLanes_2d_binop (a1 a0 b1 b0 : BitVec 64)
    (g : BitVec 64 → BitVec 64 → BitVec 64) (f : BitVec 128 → BitVec 128 → BitVec 128)
    (hf : ∀ x y : BitVec 64, (f (x.zeroExtend 128) (y.zeroExtend 128)).truncate 64 = g x y) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) f = (g a1 b1 ++ g a0 b0) := by
  dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| (((f (((a1 ++ a0) >>> (i * 64)) &&& 0xffffffffffffffff#128)
                   (((b1 ++ b0) >>> (i * 64)) &&& 0xffffffffffffffff#128)) &&&
                0xffffffffffffffff#128) <<< (i * 64))) 0#128 = (g a1 b1 ++ g a0 b0)
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, mask_lo128, mask_hi128]
  rw [← hf a0 b0, ← hf a1 b1]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [BitVec.truncate_eq_setWidth, hk, hk64]
  · simp [BitVec.truncate_eq_setWidth, hk, hk64, show k - 64 < 64 by omega, show k - 64 < 128 by omega]

theorem bv128_truncate64_append (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]

theorem evalSimdInsDupVec_dup2d (x : BitVec 64) :
    VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 = (x ++ x) := by
  change Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& 0xffffffffffffffff#128) = x ++ x
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  change (List.range 2).foldl (fun acc i =>
      acc ||| ((((x.zeroExtend 128 &&& 0xffffffffffffffff#128) &&& 0xffffffffffffffff#128) <<< (i * 64)))) 0#128 =
    x ++ x
  simp only [List.range, List.range.loop, List.foldl, Nat.zero_mul, Nat.one_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc, BitVec.and_self]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [hk, hk64]
  · simp [hk, hk64, show k - 64 < 64 by omega]

theorem evalSimdInsDupGpr_hi64 (hi lo : BitVec 64) :
    VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) = hi := by
  change (Arm64.getSimdLane (hi ++ lo : BitVec 128) 64 1).truncate 64 = hi
  rw [Arm64.getSimdLane, mask64_128_eq]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hk, show ¬(64 + k < 64) by omega]

theorem evalSimdThreeSame_add2d (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true false 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((a1 + b1) ++ (a0 + b0)) := by
  change Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (· + ·) = _
  refine zipSimdLanes_2d_binop a1 a0 b1 b0 (· + ·) (· + ·) fun x y => ?_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide) : x.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (Nat.lt_trans y.isLt (by decide) : y.toNat < 2 ^ 128)]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 64, by decide⟩

theorem evalSimdThreeSame_sub2d (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((a1 - b1) ++ (a0 - b0)) := by
  change Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (· - ·) = _
  refine zipSimdLanes_2d_binop a1 a0 b1 b0 (· - ·) (· - ·) fun x y => ?_
  apply BitVec.eq_of_toNat_eq; have hy64 := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide) : x.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (Nat.lt_trans y.isLt (by decide) : y.toNat < 2 ^ 128)]
  have h128 : 2 ^ 128 - y.toNat + x.toNat = (2 ^ 64 - y.toNat + x.toNat) + (2 ^ 64 - 1) * 2 ^ 64 := by omega
  rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 64, by decide⟩, h128, Nat.add_mul_mod_self_right]

theorem evalSimdThreeSame_and16b (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 (a1 ++ a0) (b1 ++ b0) 0#128 =
      ((a1 &&& b1) ++ (a0 &&& b0)) := by
  change ((a1 ++ a0 : BitVec 128) &&& (b1 ++ b0 : BitVec 128)) = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64 <;> simp [hk, hk64]

theorem evalSimdExt_8 (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) = (b0 ++ a1) := by
  change (((b1 ++ b0 : BitVec 128) ++ (a1 ++ a0 : BitVec 128) : BitVec 256) >>> 64).truncate 128 = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hk64 : k < 64
  · simp [BitVec.truncate_eq_setWidth, hk, hk64, show 64 + k < 128 by omega, show ¬(64 + k < 64) by omega]
  · simp [BitVec.truncate_eq_setWidth, hk, hk64, show ¬(64 + k < 128) by omega,
      show 64 + k - 128 = k - 64 by omega, show k - 64 < 64 by omega]

theorem evalSimdImmShift_usra_2d_51 (n1 n0 d1 d0 : BitVec 64) :
    VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (n1 ++ n0) (d1 ++ d0) =
      ((d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51))) := by
  have hunf : VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (n1 ++ n0) (d1 ++ d0) =
      Arm64.zipSimdLanes true 64 (n1 ++ n0) (d1 ++ d0)
        (fun lane acc => acc + Arm64.intToSimdLane 64 (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) 51 false)) := by
    dsimp only [VDec.IR.evalSimdImmShiftVal]; simp (config := { decide := true }) only [↓reduceIte]; rfl
  rw [hunf]
  refine zipSimdLanes_2d_binop n1 n0 d1 d0 (fun n d => d + (n >>> 51)) _ fun n d => ?_
  have hushr : Arm64.intToSimdLane 64 (Arm64.aslRShr (Arm64.simdLaneUInt 64 (n.zeroExtend 128)) 51 false) =
      (n >>> 51).zeroExtend 128 := by
    have hm : ((n.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)).toNat = n.toNat := by
      have heq : n.zeroExtend 128 &&& 0xffffffffffffffff#128 = n.zeroExtend 128 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        by_cases hk64 : k < 64
        · simp [hk, hk64]
        · simp [hk, hk64, BitVec.getLsbD_of_ge n k (by omega)]
      rw [mask64_128_eq, heq, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans n.isLt (by decide))]
    dsimp only [Arm64.simdLaneUInt, Arm64.aslRShr, Arm64.intToSimdLane]
    simp only [show (51 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hm]
    rw [show Int.ofNat n.toNat / Int.ofNat (1 <<< 51) = Int.ofNat (n.toNat >>> 51) by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]; rfl]
    have hlt : n.toNat >>> 51 < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) n.isLt
    have hofInt : BitVec.ofInt 64 (Int.ofNat (n.toNat >>> 51)) = n >>> 51 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt]; exact Nat.mod_eq_of_lt hlt
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hk64 : k < 64
    · have hze : (BitVec.ofInt 128 (Int.ofNat (n.toNat >>> 51))).getLsbD k =
          (BitVec.ofInt 64 (Int.ofNat (n.toNat >>> 51))).getLsbD k := by
        change (BitVec.ofNat 128 _).getLsbD k = (BitVec.ofNat 64 _).getLsbD k
        rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]; simp [hk, hk64]
      rw [mask64_128_eq, BitVec.getLsbD_and, getLsbD_mask64_128, decide_eq_true hk64, Bool.and_true,
        hze, congrArg (fun u => u.getLsbD k) hofInt, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
      simp [hk]
    · rw [mask64_128_eq, BitVec.getLsbD_and, getLsbD_mask64_128, decide_eq_false hk64, Bool.and_false,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (n >>> 51) k (by omega)]
      simp [hk]
  rw [hushr]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    Nat.mod_eq_of_lt (Nat.lt_trans (n >>> 51).isLt (by decide) : (n >>> 51).toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (Nat.lt_trans d.isLt (by decide) : d.toNat < 2 ^ 128)]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 64, by decide⟩

/-! ## 6. Shared `Completed51Point`, Field Arithmetic, & Inlined `to_bytes` Packing Helpers -/

theorem lit_bias16_0_movk :
    ((18446744073709551312#64 &&& 281474976710655#64) ||| 35747322042253312#64) = bias16_0 := rfl
theorem lit_bias16_k : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
theorem lit_mask51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
theorem zext64_19 : (19#32 : BitVec 32).zeroExtend 64 = 19#64 := rfl
theorem zext64_trunc32_19 : (BitVec.truncate 32 19#64).zeroExtend 64 = 19#64 := rfl
theorem mod64_51_eq : (51 : Nat) % 64 = 51 := rfl
theorem simd_dup_cond_f : (!false && (1#4 == 7#4 || 1#4 == 5#4)) = false := rfl
theorem simd_dup_cond_t : (!false && (1#4 == 1#4 || 1#4 == 3#4)) = true := rfl
theorem simd_umov_cond_t : (!false && (7#4 == 7#4 || 7#4 == 5#4)) = true := rfl
theorem trunc32_ushr51_eq (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (x >>> 51)) = x >>> 51 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, BitVec.getLsbD_of_ge x (51 + i) (by omega)]
theorem bv64_shl1_eq_add (x : BitVec 64) : x <<< 1 = x + x := by bv_omega
theorem sub_add_eq_add_sub (a b c : BitVec 64) : (a - b) + c = a + c - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) c, ← BitVec.add_assoc]

theorem ptsTo_completed51_u64x20 (p : BitVec 64) (dq : Dfrac) (c : Completed51Point) :
    ptsTo p dq (completed51Bytes c) =
      (ptsTo p dq (leBytes64 c.X.l0) ∗ ptsTo (p + 8#64) dq (leBytes64 c.X.l1) ∗
       ptsTo (p + 16#64) dq (leBytes64 c.X.l2) ∗ ptsTo (p + 24#64) dq (leBytes64 c.X.l3) ∗
       ptsTo (p + 32#64) dq (leBytes64 c.X.l4) ∗
       ptsTo (p + 40#64) dq (leBytes64 c.Y.l0) ∗ ptsTo (p + 48#64) dq (leBytes64 c.Y.l1) ∗
       ptsTo (p + 56#64) dq (leBytes64 c.Y.l2) ∗ ptsTo (p + 64#64) dq (leBytes64 c.Y.l3) ∗
       ptsTo (p + 72#64) dq (leBytes64 c.Y.l4) ∗
       ptsTo (p + 80#64) dq (leBytes64 c.Z.l0) ∗ ptsTo (p + 88#64) dq (leBytes64 c.Z.l1) ∗
       ptsTo (p + 96#64) dq (leBytes64 c.Z.l2) ∗ ptsTo (p + 104#64) dq (leBytes64 c.Z.l3) ∗
       ptsTo (p + 112#64) dq (leBytes64 c.Z.l4) ∗
       ptsTo (p + 120#64) dq (leBytes64 c.T.l0) ∗ ptsTo (p + 128#64) dq (leBytes64 c.T.l1) ∗
       ptsTo (p + 136#64) dq (leBytes64 c.T.l2) ∗ ptsTo (p + 144#64) dq (leBytes64 c.T.l3) ∗
       ptsTo (p + 152#64) dq (leBytes64 c.T.l4)) := by
  have hl := length_fe51Bytes; unfold completed51Bytes
  iterate 3 (rw [ptsTo_append (by simp [hl])])
  simp only [List.length_append, hl, Nat.reduceAdd, fe51Bytes_eq_u64x5,
    BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem completed51Uninit160_split16 (p : BitVec 64) :
    ptsToUninit p 160 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
      ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
      ptsToUninit (p + 144#64) 16 := by
  refine Entails.of_eq ?_
  rw [show (160 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem bv8_eq_of_bits {x y : BitVec 8} (h : ∀ b < 8, x.getLsbD b = y.getLsbD b) : x = y :=
  BitVec.eq_of_getLsbD_eq h

theorem trunc8_trunc32 (x : BitVec 64) : (x.truncate 32).truncate 8 = x.truncate 8 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide)]

theorem trunc8_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply bv8_eq_of_bits; intro b hb; simp [hb, show b < 32 by omega]

theorem trunc32_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]

private theorem bv8_eq_of_fin8 {x y : BitVec 8}
    (h : x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 ∧ x.getLsbD 2 = y.getLsbD 2 ∧
      x.getLsbD 3 = y.getLsbD 3 ∧ x.getLsbD 4 = y.getLsbD 4 ∧ x.getLsbD 5 = y.getLsbD 5 ∧
      x.getLsbD 6 = y.getLsbD 6 ∧ x.getLsbD 7 = y.getLsbD 7) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

local macro "bv8_cases" : tactic =>
  `(tactic| (
    apply bv8_eq_of_fin8
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Arm64.evalBitfield, mask51, show (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false from rfl]))

theorem vdec64_byte6 (u0 u1 : BitVec 64) :
    (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8 =
      (((u0 &&& mask51) >>> 48) ||| ((u1 &&& mask51) <<< 3)).truncate 8 := by bv8_cases

theorem vdec64_byte12 (u1 u2 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8 =
      (((u1 &&& mask51) >>> 45) ||| ((u2 &&& mask51) <<< 6)).truncate 8 := by bv8_cases

theorem vdec64_byte19 (u2 u3 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8 =
      (((u2 &&& mask51) >>> 50) ||| ((u3 &&& mask51) <<< 1)).truncate 8 := by bv8_cases

theorem vdec64_byte25 (u3 u4 : BitVec 64) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8 =
      (((u3 &&& mask51) >>> 47) ||| ((u4 &&& mask51) <<< 4)).truncate 8 := by bv8_cases

theorem vdec64_byte31 (u4 : BitVec 64) :
    (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8 = ((u4 &&& mask51) >>> 44).truncate 8 := by bv8_cases

theorem vdec64_byte31_signed (u4 : BitVec 64) (neg : Bool) :
    ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 32 |||
      ((if neg then (1#64 : BitVec 64) else 0#64).truncate 32 <<< 7)).truncate 8 =
      (((u4 &&& mask51) >>> 44).truncate 8 ||| if neg then 0x80#8 else 0x00#8) := by
  cases neg <;> bv8_cases

theorem fe51_pack_eq_natToLeBytes (fe : Fe51) (hw : Fe51Wide fe) :
    let w := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let q := fe51Quot w
    let u0 := w.l0 + q * 19#64
    let u1 := w.l1 + (u0 >>> 51)
    let u2 := w.l2 + (u1 >>> 51)
    let u3 := w.l3 + (u2 >>> 51)
    let u4 := w.l4 + (u3 >>> 51)
    packLimbs51ToBytes32
      ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ =
      natToLeBytes 32 (fe51ToFp fe) := by
  simpa only [fe51ToBytesPure, fe51CanonLimbs, fe51CanonFromWeak] using fe51ToBytesPure_eq_natToLeBytes hw

theorem uninit32_split_q4 (p : BitVec 64) :
    ptsToUninit p 32 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem uninit8_split_bytes (p : BitVec 64) :
    ptsToUninit p 8 ⊢
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) 1 ∗
      ptsToUninit (p + 4#64) 1 ∗ ptsToUninit (p + 5#64) 1 ∗ ptsToUninit (p + 6#64) 1 ∗ ptsToUninit (p + 7#64) 1 :=
  Entails.of_eq (ptsToUninit8_eq p)

theorem uninit8_split_bytes_off (p : BitVec 64) (off : Nat) :
    ptsToUninit (p + BitVec.ofNat 64 off) 8 ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 1)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 2)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 3)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 4)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 5)) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 6)) 1 ∗ ptsToUninit (p + BitVec.ofNat 64 (off + 7)) 1 := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using uninit8_split_bytes (p + BitVec.ofNat 64 off)

theorem ptsTo_join8 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full [b1] ∗
    ptsTo (p + 2#64) .full [b2] ∗ ptsTo (p + 3#64) .full [b3] ∗
    ptsTo (p + 4#64) .full [b4] ∗ ptsTo (p + 5#64) .full [b5] ∗
    ptsTo (p + 6#64) .full [b6] ∗ ptsTo (p + 7#64) .full [b7] ⊢
      ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  refine Entails.of_eq ?_
  change _ = ptsTo p .full ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ ([b4] ++ ([b5] ++ ([b6] ++ [b7])))))))
  iterate 7 (rw [AtomSep.ptsTo_append (by simp)])
  simp only [List.length_singleton, BitVec.add_assoc]; rfl

theorem ptsTo_join8_off (p : BitVec 64) (off : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsTo (p + BitVec.ofNat 64 off) .full [b0] ∗ ptsTo (p + BitVec.ofNat 64 (off + 1)) .full [b1] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 2)) .full [b2] ∗ ptsTo (p + BitVec.ofNat 64 (off + 3)) .full [b3] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 4)) .full [b4] ∗ ptsTo (p + BitVec.ofNat 64 (off + 5)) .full [b5] ∗
    ptsTo (p + BitVec.ofNat 64 (off + 6)) .full [b6] ∗ ptsTo (p + BitVec.ofNat 64 (off + 7)) .full [b7] ⊢
      ptsTo (p + BitVec.ofNat 64 off) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using
    ptsTo_join8 (p + BitVec.ofNat 64 off) b0 b1 b2 b3 b4 b5 b6 b7

theorem ptsTo_join_q4 (p : BitVec 64) (q0 q1 q2 q3 : List (BitVec 8))
    (h0 : q0.length = 8) (h1 : q1.length = 8) (h2 : q2.length = 8) (h3 : q3.length = 8) :
    ptsTo p .full q0 ∗ ptsTo (p + 8#64) .full q1 ∗
    ptsTo (p + 16#64) .full q2 ∗ ptsTo (p + 24#64) .full q3 ⊢
      ptsTo p .full (q0 ++ q1 ++ q2 ++ q3) := by
  refine Entails.of_eq ?_
  rw [List.append_assoc, List.append_assoc,
      AtomSep.ptsTo_append (by simp [h0, h1, h2, h3]), h0,
      AtomSep.ptsTo_append (by simp [h1, h2, h3]), h1,
      AtomSep.ptsTo_append (by simp [h2, h3]), h2]
  simp only [BitVec.add_assoc]; rfl

private theorem byte_shift_mask51 (u : BitVec 64) (s : Nat) (hs : s ≤ 43) :
    (u >>> s).truncate 8 = ((u &&& mask51) >>> s).truncate 8 := by
  apply bv8_eq_of_bits; intro b hb
  have hm : ∀ k : Fin 51, mask51.getLsbD k.val = true := by decide
  simp [BitVec.truncate_eq_setWidth, hb, hm ⟨s + b, by omega⟩]

theorem pack32_with_last31 (u0 u1 u2 u3 u4 : BitVec 64) (last31 : BitVec 8) :
    [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
     (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
     (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
     (u1 >>> 5).truncate 8] ++
    [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
     (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
    [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
     (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
    [(u3 >>> 39).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
     (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
     (u4 >>> 36).truncate 8, last31] =
    (let m0 := u0 &&& mask51; let m1 := u1 &&& mask51; let m2 := u2 &&& mask51
     let m3 := u3 &&& mask51; let m4 := u4 &&& mask51
     [m0.truncate 8, (m0 >>> 8).truncate 8, (m0 >>> 16).truncate 8, (m0 >>> 24).truncate 8,
      (m0 >>> 32).truncate 8, (m0 >>> 40).truncate 8, ((m0 >>> 48) ||| (m1 <<< 3)).truncate 8,
      (m1 >>> 5).truncate 8, (m1 >>> 13).truncate 8, (m1 >>> 21).truncate 8, (m1 >>> 29).truncate 8,
      (m1 >>> 37).truncate 8, ((m1 >>> 45) ||| (m2 <<< 6)).truncate 8, (m2 >>> 2).truncate 8,
      (m2 >>> 10).truncate 8, (m2 >>> 18).truncate 8, (m2 >>> 26).truncate 8, (m2 >>> 34).truncate 8,
      (m2 >>> 42).truncate 8, ((m2 >>> 50) ||| (m3 <<< 1)).truncate 8, (m3 >>> 7).truncate 8,
      (m3 >>> 15).truncate 8, (m3 >>> 23).truncate 8, (m3 >>> 31).truncate 8, (m3 >>> 39).truncate 8,
      ((m3 >>> 47) ||| (m4 <<< 4)).truncate 8, (m4 >>> 4).truncate 8, (m4 >>> 12).truncate 8,
      (m4 >>> 20).truncate 8, (m4 >>> 28).truncate 8, (m4 >>> 36).truncate 8, last31]) := by
  simp only [List.cons_append, List.nil_append]
  have hb0 : u0.truncate 8 = (u0 &&& mask51).truncate 8 := by simpa using byte_shift_mask51 u0 0 (by decide)
  rw [hb0, byte_shift_mask51 u0 8 (by decide), byte_shift_mask51 u0 16 (by decide),
      byte_shift_mask51 u0 24 (by decide), byte_shift_mask51 u0 32 (by decide), byte_shift_mask51 u0 40 (by decide),
      vdec64_byte6 u0 u1, byte_shift_mask51 u1 5 (by decide), byte_shift_mask51 u1 13 (by decide),
      byte_shift_mask51 u1 21 (by decide), byte_shift_mask51 u1 29 (by decide), byte_shift_mask51 u1 37 (by decide),
      vdec64_byte12 u1 u2, byte_shift_mask51 u2 2 (by decide), byte_shift_mask51 u2 10 (by decide),
      byte_shift_mask51 u2 18 (by decide), byte_shift_mask51 u2 26 (by decide), byte_shift_mask51 u2 34 (by decide),
      byte_shift_mask51 u2 42 (by decide), vdec64_byte19 u2 u3, byte_shift_mask51 u3 7 (by decide),
      byte_shift_mask51 u3 15 (by decide), byte_shift_mask51 u3 23 (by decide), byte_shift_mask51 u3 31 (by decide),
      byte_shift_mask51 u3 39 (by decide), vdec64_byte25 u3 u4, byte_shift_mask51 u4 4 (by decide),
      byte_shift_mask51 u4 12 (by decide), byte_shift_mask51 u4 20 (by decide), byte_shift_mask51 u4 28 (by decide),
      byte_shift_mask51 u4 36 (by decide)]

theorem pack32_plain_eq (u0 u1 u2 u3 u4 : BitVec 64) :
    [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
     (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
     (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
     (u1 >>> 5).truncate 8] ++
    [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
     (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
    [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
     (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
    [(u3 >>> 39).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
     (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
     (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8] =
    packLimbs51ToBytes32
      ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ := by
  rw [pack32_with_last31, vdec64_byte31 u4]; rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
