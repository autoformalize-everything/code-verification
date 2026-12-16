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
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoVarint

/-!
# Shared SPQR Protobuf `CallSpec`, Lifting & Block Combinators (`ProtoEncodeMsgV2Defs`)

Internal ProofLib V2 helper module sharing:
1. `SpqrByteVecCapOwn` / `SpqrByteVecOwn` IPM open/close & niche-tag helpers.
2. Thin V2 `CallSpec` & `FnSpecAt` adapters for `prost::encoding::{encode_varint, message::encode}`
   and `prost::Message::encoded_len` across `ProtoEncodeMsg*` and `ProtoEncodeStateVDecBase`.
3. Shared V2 entry-lifting wrappers (`lift_msgEncodeFixed_v2`, `lift_msgEncodeDyn1_v2`,
   `lift_chainParams_v2`) and reusable IR block combinators (`msgBytes4BodyRet_wp`,
   `msgBytes4RegRet_wp`, `msgBytes4Ret_wp`, `msgBytes6Body_wp`, `msgBytes5_wp`, `msgUcPrefix_wp`)
   across `ProtoEncodeMsgA`, `ProtoEncodeMsgCBase`, and `ProtoEncodeMsgC`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit addPState)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VDec.IR (Val BlockId BasicBlock IRFn)
open VDec.Lift (FnMachCFG FnHints checkFnDecompiled)
open VDec.V2 (CallCfg wpBlock wpBlock_step checkFnCallSpecShape allSigsStrong)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ProtoAuthenticator)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  SpqrByteVecCapOwn uninit_split_at prostEncodeVarintCapSpec prostMsgEncodeChainParamsCapSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  bv64_len_toNat list_nil_of_bv64_len_eq_zero encodeBytesField_nil bytesField_split
  VecCapFacts spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice VecBody vecBody_of_pos
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  memcpyUninitV2Spec fnSpecAt_memcpyUninit encLenV2Spec
  ofNat_add_one sub_eq_cap_ne_len sub_hi_false cmn1_ofNat_eq_false
  ptsToU64_open ptsToU64_close liftFn_abiCallOk_liveVen_deadBlocks
)

/-! ## 1. SPQR Byte-Vector & Niche Helpers -/

public theorem uninit_len_toNat {p : BitVec 64} {fbs : List (BitVec 8)} {c : Nat}
    (hle : fbs.length ≤ c) (hc : c < 2 ^ 63) :
    ptsToUninit p fbs.length = ptsToUninit p (BitVec.ofNat 64 fbs.length).toNat := by
  rw [bv64_len_toNat hle hc]

public theorem cmn1_niche_eq_true :
    ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true := by
  decide

public theorem vecCap_facts {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs := by
  unfold SpqrByteVecCapOwn
  iStart as [%hv hbody]
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  iFrame!
  exact ⟨⟨h1, h3, h4, h5⟩, h2⟩

public theorem vecBody_close (block : BitVec 64 → Nat → SepProp) (bPtr : BitVec 64)
    (dq : Dfrac) (c : Nat) (fbs : List (BitVec 8)) (hpos : 0 < fbs.length) (hle : fbs.length ≤ c) :
    (ptsTo bPtr dq fbs ∗
     (if dq = .full then
        ptsToUninit (bPtr + BitVec.ofNat 64 fbs.length) (c - fbs.length) ∗ block bPtr c
      else emp)) ⊢
    VecBody block bPtr dq c fbs := by
  rw [vecBody_of_pos block bPtr dq c fbs hpos hle]
  exact Entails.rfl

public theorem vecCap_open {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hcap : 0 < cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗
      ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) := by
  unfold SpqrByteVecCapOwn
  rw [ite_eq_right (fun h => absurd h (by omega))]
  iStart as [%hp [hcapW [hbufW [hlenW [hbuf hu]]]]]
  rcases hp with ⟨h1, h2, h3, h4, h5⟩
  iFrame!
  exact ⟨⟨h1, h3, h4, h5⟩, h2⟩

public theorem vecCap_close_u8 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hfit : curBs.length + 1 ≤ cap) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (curBs.length + 1))) ∗
     ptsTo bufPtr .full curBs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
  have h := spqrByteVecCapOwn_close_byte curBs b hvf hfit
  rw [ofNat_add_one] at h
  exact h

public theorem vecCap_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs sliceBs : List (BitVec 8)) (hcap : 0 < cap)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hfit : curBs.length + sliceBs.length ≤ cap) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
     ptsTo (vecPtr + 16#64) .full
       (leBytes64 (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 sliceBs.length)) ∗
     ptsTo bufPtr .full curBs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full sliceBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + sliceBs.length))
       (cap - (curBs.length + sliceBs.length))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ sliceBs) :=
  spqrByteVecCapOwn_close_slice curBs sliceBs hcap hvf hfit

public theorem vecOwn_open (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block p dq bs ⊢
      ∃ₛ c : Nat, ∃ₛ ptr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + c ≤ 2 ^ 64⌝ ∗
        ptsTo p dq (leBytes64 (BitVec.ofNat 64 c)) ∗
        ptsTo (p + 8#64) dq (leBytes64 ptr) ∗
        ptsTo (p + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        VecBody block ptr dq c bs := Entails.rfl

public theorem vecOwn_close (block : BitVec 64 → Nat → SepProp) (p ptr : BitVec 64)
    (dq : Dfrac) (c : Nat) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + c ≤ 2 ^ 64) :
    (ptsTo p dq (leBytes64 (BitVec.ofNat 64 c)) ∗
     ptsTo (p + 8#64) dq (leBytes64 ptr) ∗
     ptsTo (p + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     VecBody block ptr dq c bs) ⊢
    SpqrByteVecOwn block p dq bs := by
  iStart as [h0 [h8 [h16 hbody]]]
  unfold SpqrByteVecOwn
  iExists c
  iExists ptr
  iFrame!

/-! ## 2. V2 `CallSpec` & `FnSpecAt` Adapters for `prost` Callees -/

@[expose] public def encodeVarintV2Spec (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn2 (stackNeed := 48)
    (pre := fun x0 x1 =>
      ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

@[expose] public def msgEncodeFixedV2Spec (msgPtr vecPtr bufPtr : BitVec 64) (ownPred : SepProp)
    (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8)) (stackNeed : Nat) : CallSpec :=
  CallSpec.fn2 (stackNeed := stackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = msgPtr ∧ x1 = vecPtr ∧ bs.length + outBytes.length ≤ cap⌝ ∗
      ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))

@[expose] public def msgEncodeDyn0V2Spec (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8))
    (stackNeed : Nat) : CallSpec :=
  CallSpec.fn3_void (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBytes.length ≤ cap⌝ ∗
      ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))

@[expose] public def msgEncodeDyn1V2Spec (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (ownPred : SepProp) (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8))
    (stackNeed : Nat) : CallSpec :=
  CallSpec.fn3 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧ bs.length + outBytes.length ≤ cap⌝ ∗
      ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))

@[expose] public def chainParamsV2Spec (tag : BitVec 32) (p : ChainParamsPB)
    (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn4 (stackNeed := 96)
    (pre := fun x0 x1 x2 x3 =>
      ⌜x0.truncate 32 = tag ∧ x1.truncate 32 = p.maxJump ∧ x2.truncate 32 = p.maxOooKeys ∧
        x3 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
        bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs)
    (post := fun _ _ _ _ _ =>
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p))

section FnSpecAdapters

variable {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]

private theorem fnSpecAt_adapt {s1 : AtomSep.AbiSpec} {s2 : CallSpec}
    (h : AbiCallOk onExit addr ctx s1 s2.sig.flavor)
    (hle : s1.stackNeed ≤ s2.toAbiSpec.stackNeed := by exact Nat.le_refl _)
    (hpre : ∀ rb, s2.toAbiSpec.pre rb ⊢ s1.pre rb := by intro _; exact Entails.rfl)
    (hpost : ∀ rb rb', s1.post rb rb' ⊢ s2.toAbiSpec.post rb rb' := by intro _ _; exact Entails.rfl) :
    ctx ⊢ FnSpecAt onExit addr s2 :=
  fnSpecAt_of_abiCallOk (AbiCallOk.conseq hle hpre hpost h)

public theorem fnSpecAt_encLen {selfPtr : BitVec 64} {ownPred : SepProp} {encLen stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx (prostEncodedLenSpec selfPtr ownPred encLen stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr (encLenV2Spec selfPtr ownPred encLen stackNeed) :=
  fnSpecAt_adapt h

public theorem fnSpecAt_encodeVarint {val vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (h : AbiCallOk onExit addr ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)) :
    ctx ⊢ FnSpecAt onExit addr (encodeVarintV2Spec val vecPtr bufPtr cap bs) :=
  fnSpecAt_adapt h

public theorem fnSpecAt_msgEncodeFixed {msgPtr vecPtr bufPtr : BitVec 64} {ownPred : SepProp}
    {outBytes : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)} {stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr
      (msgEncodeFixedV2Spec msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) :=
  fnSpecAt_adapt h

public theorem fnSpecAt_msgEncodeDyn0 {tag : BitVec 32} {msgPtr vecPtr bufPtr : BitVec 64}
    {ownPred : SepProp} {outBytes : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)}
    {stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr
      (msgEncodeDyn0V2Spec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) :=
  fnSpecAt_adapt h

public theorem fnSpecAt_msgEncodeDyn1 {tag : BitVec 32} {msgPtr vecPtr bufPtr : BitVec 64}
    {ownPred : SepProp} {outBytes : List (BitVec 8)} {cap : Nat} {bs : List (BitVec 8)}
    {stackNeed : Nat}
    (h : AbiCallOk onExit addr ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)) :
    ctx ⊢ FnSpecAt onExit addr
      (msgEncodeDyn1V2Spec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) :=
  fnSpecAt_adapt h

public theorem fnSpecAt_chainParams {tag : BitVec 32} {p : ChainParamsPB}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (h : AbiCallOk onExit addr ctx (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs)) :
    ctx ⊢ FnSpecAt onExit addr (chainParamsV2Spec tag p vecPtr bufPtr cap bs) :=
  fnSpecAt_adapt h

end FnSpecAdapters

/-! ## 3. Shared V2 Entry-Lifting Wrappers (`msgEncodeFixed`, `msgEncodeDyn1`, `chainParams`) -/

section LiftV2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem lift_v2_emptyAllocas (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints)
    (fn : IRFn) (spec : CallSpec) (deadBlocks : List BlockId) (mcs : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ (m.markDeadBlocks deadBlocks).liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (halloc : (fn.markDeadBlocks deadBlocks).allocas = [])
    (hentryIR : (fn.markDeadBlocks deadBlocks).entry = 0)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + mcs)
    (hnoGot : m.gotTargets = []) (hentry0 : m.entryOff = 0)
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true)
    (hstrong : allSigsStrong m.symSigs = true)
    (hok : ∀ (ab : VDec.IR.AllocaId → BitVec 64) (args : List Val),
      VDec.V2.ArgsMatchSig spec.sig args →
      (ctx ∗ spec.pre (VDec.V2.abiValsOfVals args)) ⊢
        wpBlock onExit
          (CallCfg.ofFn pl (m.markDeadBlocks deadBlocks) hints mcs spec.sig.flavor)
          (fn.markDeadBlocks deadBlocks) ab
          (fun rv => spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv))
          0 args
          (fun rv => spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor := by
  refine liftFn_abiCallOk_liveVen_deadBlocks atom m hints fn spec deadBlocks mcs
    hcode hven hdec ?_ (hstack := hstack) (hnoGot := hnoGot) (hentry0 := hentry0)
    (hchkShape := hchkShape) (hstrong := hstrong)
  intro ab args hm
  rw [halloc, hentryIR]
  dsimp only [VDec.IR.allocasUninit]
  rw [show (fun rv : List Val =>
        spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv) ∗ emp) =
      (fun rv => spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv))
      by funext _; exact AtomSep.sepConj_emp _]
  simp only [AtomSep.sepConj_emp]
  exact hok ab args hm

private theorem argsMatch_c2 {s : Nat} {args : List Val}
    (hm : VDec.V2.ArgsMatchSig (CallSig.c 2 1 s) args) :
    ∃ x0 x1, args = [.i64 x0, .i64 x1] := by
  dsimp only [CallSig.c] at hm
  rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] from rfl] at hm
  rcases args with _ | ⟨_ | x0 | _ | _, _ | ⟨_ | x1 | _ | _, _ | _⟩⟩ <;>
    first | exact ⟨x0, x1, rfl⟩ | exact False.elim hm | exact False.elim hm.1
          | exact False.elim hm.2 | exact False.elim hm.2.1 | exact False.elim hm.2.2

private theorem argsMatch_c3 {s : Nat} {args : List Val}
    (hm : VDec.V2.ArgsMatchSig (CallSig.c 3 1 s) args) :
    ∃ x0 x1 x2, args = [.i64 x0, .i64 x1, .i64 x2] := by
  dsimp only [CallSig.c] at hm
  rw [show AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] from rfl] at hm
  rcases args with _ | ⟨_ | x0 | _ | _, _ | ⟨_ | x1 | _ | _, _ | ⟨_ | x2 | _ | _, _ | _⟩⟩⟩ <;>
    first | exact ⟨x0, x1, x2, rfl⟩ | exact False.elim hm | exact False.elim hm.1
          | exact False.elim hm.2 | exact False.elim hm.2.1 | exact False.elim hm.2.2
          | exact False.elim hm.2.2.1 | exact False.elim hm.2.2.2

private theorem argsMatch_c4 {s : Nat} {args : List Val}
    (hm : VDec.V2.ArgsMatchSig (CallSig.c 4 1 s) args) :
    ∃ x0 x1 x2 x3, args = [.i64 x0, .i64 x1, .i64 x2, .i64 x3] := by
  dsimp only [CallSig.c] at hm
  rw [show AtomSep.ABI.V2.RegLoc.gprs 4 = [.x 0, .x 1, .x 2, .x 3] from rfl] at hm
  rcases args with _ | ⟨_ | x0 | _ | _, _ | ⟨_ | x1 | _ | _,
      _ | ⟨_ | x2 | _ | _, _ | ⟨_ | x3 | _ | _, _ | _⟩⟩⟩⟩ <;>
    first | exact ⟨x0, x1, x2, x3, rfl⟩ | exact False.elim hm | exact False.elim hm.1
          | exact False.elim hm.2 | exact False.elim hm.2.1 | exact False.elim hm.2.2
          | exact False.elim hm.2.2.1 | exact False.elim hm.2.2.2
          | exact False.elim hm.2.2.2.1 | exact False.elim hm.2.2.2.2

public theorem lift_msgEncodeFixed_v2 (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints)
    (fn : IRFn) (deadBlocks : List BlockId) (mcs stackNeed : Nat)
    (msgPtr vecPtr bufPtr : BitVec 64) (ownPred : SepProp)
    (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ (m.markDeadBlocks deadBlocks).liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn .sysv = true)
    (hwp : ∀ (ab : VDec.IR.AllocaId → BitVec 64),
      bs.length + outBytes.length ≤ cap →
      (□ ctx ∗ ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) ⊢
        wpBlock onExit
          (CallCfg.ofFn pl (m.markDeadBlocks deadBlocks) hints mcs .sysv)
          (fn.markDeadBlocks deadBlocks) ab
          (fun _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))
          0 [.i64 msgPtr, .i64 vecPtr]
          (fun _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)))
    (halloc : (fn.markDeadBlocks deadBlocks).allocas = [] := by rfl)
    (hentryIR : (fn.markDeadBlocks deadBlocks).entry = 0 := by rfl)
    (hstack : stackNeed = hints.layout.frameSize + mcs := by rfl)
    (hnoGot : m.gotTargets = [] := by decide) (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn (CallSig.c 2 1 stackNeed).argLocs
      (CallSig.c 2 1 stackNeed).retLocs = true := by dsimp only [CallSig.c]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) := by
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (lift_v2_emptyAllocas atom m hints fn
      (msgEncodeFixedV2Spec msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)
      deadBlocks mcs hcode hven hdec halloc hentryIR hstack hnoGot hentry0 hchkShape hstrong ?_)
  intro ab args hm
  rcases argsMatch_c2 hm with ⟨x0, x1, rfl⟩
  dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
  iStart as [#hctx [%hp [hown hvec]]]
  rcases hp with ⟨rfl, rfl, hfit⟩
  iApply (hwp ab hfit)
  iFrame!

public theorem lift_msgEncodeDyn1_v2 (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints)
    (fn : IRFn) (deadBlocks : List BlockId) (mcs stackNeed : Nat)
    (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64) (ownPred : SepProp)
    (outBytes : List (BitVec 8)) (cap : Nat) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ (m.markDeadBlocks deadBlocks).liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn .sysv = true)
    (hwp : ∀ (ab : VDec.IR.AllocaId → BitVec 64) (x0 : BitVec 64),
      x0.truncate 32 = tag → 1 ≤ tag.toNat → tag.toNat < 2 ^ 29 →
      bs.length + outBytes.length ≤ cap →
      (□ ctx ∗ ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) ⊢
        wpBlock onExit
          (CallCfg.ofFn pl (m.markDeadBlocks deadBlocks) hints mcs .sysv)
          (fn.markDeadBlocks deadBlocks) ab
          (fun _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes))
          0 [.i64 x0, .i64 msgPtr, .i64 vecPtr]
          (fun _ => ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ outBytes)))
    (halloc : (fn.markDeadBlocks deadBlocks).allocas = [] := by rfl)
    (hentryIR : (fn.markDeadBlocks deadBlocks).entry = 0 := by rfl)
    (hstack : stackNeed = hints.layout.frameSize + mcs := by rfl)
    (hnoGot : m.gotTargets = [] := by decide) (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn (CallSig.c 3 1 stackNeed).argLocs
      (CallSig.c 3 1 stackNeed).retLocs = true := by dsimp only [CallSig.c]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed) := by
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (lift_v2_emptyAllocas atom m hints fn
      (msgEncodeDyn1V2Spec tag msgPtr vecPtr bufPtr ownPred outBytes cap bs stackNeed)
      deadBlocks mcs hcode hven hdec halloc hentryIR hstack hnoGot hentry0 hchkShape hstrong ?_)
  intro ab args hm
  rcases argsMatch_c3 hm with ⟨x0, x1, x2, rfl⟩
  dsimp only [msgEncodeDyn1V2Spec, CallSpec.fn3, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
  iStart as [#hctx [%hp [hown hvec]]]
  rcases hp with ⟨hx0, rfl, rfl, h1, h29, hfit⟩
  iApply (hwp ab x0 hx0 h1 h29 hfit)
  iFrame!

public theorem lift_chainParams_v2 (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints)
    (fn : IRFn) (deadBlocks : List BlockId) (mcs : Nat)
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off ∈ (m.markDeadBlocks deadBlocks).liveCallOffsets, pl.veneerAt atom.id off = none)
    (hdec : checkFnDecompiled atom m hints fn .sysv = true)
    (hwp : ∀ (ab : VDec.IR.AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64),
      x0.truncate 32 = tag → x1.truncate 32 = p.maxJump → x2.truncate 32 = p.maxOooKeys →
      1 ≤ tag.toNat → tag.toNat < 2 ^ 29 →
      bs.length + (encodeMessage ChainParamsPB.encodeRaw tag p).length ≤ cap →
      (□ ctx ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) ⊢
        wpBlock onExit
          (CallCfg.ofFn pl (m.markDeadBlocks deadBlocks) hints mcs .sysv)
          (fn.markDeadBlocks deadBlocks) ab
          (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap
            (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p))
          0 [.i64 x0, .i64 x1, .i64 x2, .i64 vecPtr]
          (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap
            (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p)))
    (halloc : (fn.markDeadBlocks deadBlocks).allocas = [] := by rfl)
    (hentryIR : (fn.markDeadBlocks deadBlocks).entry = 0 := by rfl)
    (hstack : (96 : Nat) = hints.layout.frameSize + mcs := by rfl)
    (hnoGot : m.gotTargets = [] := by decide) (hentry0 : m.entryOff = 0 := by decide)
    (hchkShape : checkFnCallSpecShape m hints fn (CallSig.c 4 1 96).argLocs
      (CallSig.c 4 1 96).retLocs = true := by dsimp only [CallSig.c]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) := by
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (lift_v2_emptyAllocas atom m hints fn
      (chainParamsV2Spec tag p vecPtr bufPtr cap bs)
      deadBlocks mcs hcode hven hdec halloc hentryIR hstack hnoGot hentry0 hchkShape hstrong ?_)
  intro ab args hm
  rcases argsMatch_c4 hm with ⟨x0, x1, x2, x3, rfl⟩
  dsimp only [chainParamsV2Spec, CallSpec.fn4, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    List.map, CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
  iStart as [#hctx [%hp hvec]]
  rcases hp with ⟨hx0, hx1, hx2, rfl, h1, h29, hfit⟩
  iApply (hwp ab x0 x1 x2 hx0 hx1 hx2 h1 h29 hfit)
  iFrame!

end LiftV2

/-! ## 4. Shared V2/IPM Tactic Macros -/

public section

set_option hygiene false in
macro "msg_call_varint_fit" val:term "," curBs:term "," rvVar:ident "," fitTac:tactic : tactic =>
  `(tactic| (
    wp_call (encodeVarintV2Spec $val vecPtr bufPtr cap $curBs)
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        $val vecPtr bufPtr cap $curBs hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]
      iFrame!
      $fitTac
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %$rvVar hvec))

set_option hygiene false in
macro "msg_push_u8" h1:term "," d1:ident "," h2:term "," d2:ident ","
    curBs:term "," tagByte:term : tactic =>
  `(tactic| (
    iApply (wpBlock_step $h1)
    unfold $d1
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step $h2)
    unfold $d2
    rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 $curBs $tagByte hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec))

end

set_option hygiene false in
local macro "uc_call_varint" val:term "," curBs:term "," rvVar:ident "," fitTac:tactic : tactic =>
  `(tactic| (
    wp_call (encodeVarintV2Spec $val vecPtr bufPtr cap $curBs)
    iSplit
    · iApply (fnSpecAt_encodeVarint (hvarint $val $curBs))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]
      iFrame!
      $fitTac
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %$rvVar hvec))

set_option hygiene false in
local macro "msg_bytes_body_steps" hb1:term "," hb2:term "," hb3:term ","
    curBs:term "," tagByte:term "," fbs:term "," fPtr:term "," fCap:term ","
    fPos:term "," fLe:term "," f63:term "," hb:ident "," rvVar:ident : tactic =>
  `(tactic| (
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step $hb1)
    unfold msgBytesBlk1
    simp only [List.replicate, Nat.reduceAdd]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step $hb2)
    unfold msgBytesBlk2
    simp only [List.replicate, Nat.reduceAdd]
    rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one, htag]
    iDestruct (vecCap_close_u8 $curBs $tagByte hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    uc_call_varint (BitVec.ofNat 64 ($fbs).length), ($curBs ++ [$tagByte]), rvV, skip
    let midBs := ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($fbs).length)
    have hmid_len : midBs.length = ($curBs).length + 1 +
        (encodeVarint (BitVec.ofNat 64 ($fbs).length)).length := by
      dsimp only [midBs]
      simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) (by omega))
      with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    rw [vecBody_of_pos block $fPtr dq $fCap $fbs $fPos $fLe,
      uninit_split_at bufPtr midBs.length ($fbs).length cap (by omega) hbbd,
      uninit_len_toNat $fLe $f63]
    iDestruct hu as [huSlice huRest]
    iDestruct $hb as [hfData hfTail]
    iApply (wpBlock_step $hb3)
    unfold msgBytesBlk3
    simp only [List.replicate, Nat.reduceAdd]
    wp_steps
    wp_call (memcpyUninitV2Spec dq $fbs)
    iSplit
    · iApply (fnSpecAt_memcpyUninit (hmemcpy $fbs))
      iExact #hctx
    iSplitL [huSlice hfData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %$rvVar [hDst [hfData _]]
    wp_steps
    wp_jump
    iDestruct (vecCap_close_slice midBs $fbs (by omega) hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    iDestruct (vecBody_close block $fPtr dq $fCap $fbs $fPos $fLe)
      with [hfData hfTail] as hfB_new))

/-! ## 5. Shared Parametric IR Block Templates & Combinators -/

@[expose] public def msgRetBlk : BasicBlock :=
  { params := [.i64], ops := [], term := .ret [0] }

@[expose] public def msgBytes4RegBlk0 (retB b1 : BlockId) : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64], ops := [], term := .condBr (.eqZero64 3) retB [2] b1 [1, 0, 3] }

@[expose] public def msgBytes4HdrBlk0 (offL : BitVec 64) (retB b1 : BlockId) : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 offL) [], .pure .add64 [3, 0], .load .X64 false true 0],
    term := .condBr (.eqZero64 0) retB [4] b1 [3, 5, 0] }

@[expose] public def msgBytes5Blk0 (offL : BitVec 64) (nextB b1 : BlockId) (swap : Bool) : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 offL) [], .pure .add64 [3, 0], .load .X64 false true 0],
    term := .condBr (.eqZero64 0) nextB (if swap then [5, 3, 4] else [5, 4, 3]) b1 [4, 5, 0] }

@[expose] public def msgBytesBlk1 (n : Nat) (offP : BitVec 64) (d1 b2 : BlockId)
    (brArgs : List Nat) : BasicBlock :=
  { params := List.replicate n .i64,
    ops := [
      .pure (.const64 0x10#64) [], .pure .add64 [n, 0], .load .X64 false true 0,
      .load .X64 false true (n + 2), .pure (.const64 offP) [], .pure .add64 [n + 3, 0],
      .load .X64 false true 0, .pure .sub64 [3, 4], .pure .subFlags64 [4, 5]
    ],
    term := .condBr (.flags .EQ 0) d1 brArgs b2 brArgs }

@[expose] public def msgBytesBlk2 (n : Nat) (tag32 : BitVec 32) (d2 b3 : BlockId)
    (tArgs fArgs : List Nat) : BasicBlock :=
  { params := List.replicate n .i64,
    ops := [
      .pure (.const64 0x8#64) [], .pure .add64 [n, 0], .load .X64 false true 0,
      .pure (.const32 tag32) [], .pure (.const64 0x1#64) [], .pure .add64 [n + 3, 0],
      .pure (.const64 0x0#64) [], .pure .or64 [0, n + 4], .pure (.const64 0x10#64) [],
      .pure .add64 [n + 8, 0], .store .X64 0 4, .pure .add64 [7, n + 8], .store .B8 0 7,
      .pure (.const64 0x0#64) [], .pure .or64 [0, n + 11], .call 1 [5, 0] 1,
      .pure (.const64 0x10#64) [], .pure .add64 [n + 14, 0], .load .X64 false true 0,
      .load .X64 false true (n + 16), .pure .sub64 [0, 1], .pure .sub64 [n + 16, 0],
      .pure .subFlags64 [n + 17, 1]
    ],
    term := .condBr (.flags .HI 0) d2 tArgs b3 fArgs }

@[expose] public def msgBytesBlk3 (n : Nat) (nextB : BlockId) (jArgs : List Nat) : BasicBlock :=
  { params := List.replicate n .i64,
    ops := [
      .pure (.const64 0x8#64) [], .pure .add64 [n, 0], .load .X64 false true 0,
      .pure (.const64 0x0#64) [], .pure .or64 [0, n + 2], .pure (.const64 0x0#64) [],
      .pure .or64 [0, n + 3], .pure .add64 [4, n + 3], .call 0 [0, 3, 1] 1,
      .pure .add64 [n + 5, n + 6], .pure (.const64 0x10#64) [], .pure .add64 [n + 10, 0],
      .store .X64 0 2
    ],
    term := .jump nextB jArgs }

@[expose] public def msgUcBlk0 (d0 : BlockId) : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [], .pure .or64 [0, 1], .pure (.const64 0x10#64) [],
      .pure .add64 [3, 0], .load .X64 false true 0, .pure (.const64 0x0#64) [],
      .pure .or64 [0, 7], .load .X64 false true 5, .pure .sub64 [0, 3],
      .pure .subFlags64 [1, 4]
    ],
    term := .condBr (.flags .EQ 0) d0 [8, 5, 3] 1 [8, 5, 3] }

@[expose] public def msgUcBlk1 (epochOff : BitVec 64) : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [], .pure .add64 [3, 0], .load .X64 false true 0,
      .pure (.const64 0x1#64) [], .pure .add64 [5, 0], .pure (.const64 0x0#64) [],
      .pure .or64 [0, 6], .pure (.const32 0xa#32) [], .pure (.const64 0x10#64) [],
      .pure .add64 [11, 0], .store .X64 0 5, .pure .add64 [7, 11], .store .B8 0 3,
      .call 4 [4] 1, .pure (.const64 0x0#64) [], .pure .or64 [0, 15],
      .call 1 [2, 0] 1, .pure (.const64 epochOff) [], .pure .add64 [16, 0],
      .load .X64 false true 0
    ],
    term := .condBr (.eqZero64 0) 4 [18, 20] 2 [20, 0, 18] }

@[expose] public def msgUcBlk2 (d2 : BlockId) : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [], .pure .add64 [3, 0], .load .X64 false true 0,
      .load .X64 false true 5, .pure .sub64 [0, 1], .pure .subFlags64 [1, 2]
    ],
    term := .condBr (.flags .EQ 0) d2 [7, 8, 3, 6] 3 [8, 3, 7, 6] }

@[expose] public def msgUcBlk3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [], .pure .add64 [4, 0], .load .X64 false true 0,
      .pure (.const32 0x8#32) [], .pure (.const64 0x1#64) [], .pure .add64 [7, 0],
      .pure (.const64 0x10#64) [], .pure .add64 [10, 0], .store .X64 0 2,
      .pure .add64 [5, 10], .store .B8 0 5, .pure (.const64 0x0#64) [],
      .pure .or64 [0, 13], .call 1 [12, 0] 1
    ],
    term := .jump 4 [12, 15] }

@[expose] public def msgUcBlk4 (authOff : BitVec 64) : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [], .pure .or64 [0, 2], .pure (.const64 authOff) [],
      .pure .add64 [1, 0], .load .X64 false true 0, .pure (.const64 0x1#64) [],
      .pure .add64 [1, 0], .pure .addFlags64 [2, 1]
    ],
    term := .condBr (.flags .EQ 0) 6 [9, 8, 4] 5 [8, 4, 9] }

@[expose] public def msgUcBlk5 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0x0#64) [], .pure .or64 [0, 3], .call 2 [3, 0] 1],
    term := .jump 6 [3, 5, 0] }

section BytesComb

variable {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ir : IRFn}
  {ab : VDec.IR.AllocaId → BitVec 64} {ctx : SepProp} [SepPersistent ctx]
  {block : BitVec 64 → Nat → SepProp} {post : List Val → SepProp}
  {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat}

section BytesFieldComb

variable {tag : BitVec 32} {tagByte : BitVec 8} {tag32 : BitVec 32}
  {fieldBs curBs : List (BitVec 8)} {b1 b2 b3 d1 d2 : BlockId}

/-- Shared non-empty 4-param final bytes-field body (`b1..b3 + retB`) across `Auth`, `EpochDir`,
`EkSentCt1`, and `Ct1Sent`. -/
public theorem msgBytes4BodyRet_wp {ptr_f ptrOff : BitVec 64} {outFull : List (BitVec 8)}
    {cap_f : Nat} {retB : BlockId} (otherFields : SepProp)
    (hvarint : ∀ val cur, AbiCallOk onExit (cfg.symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur))
    (hmemcpy : ∀ srcBs, AbiCallOk onExit (cfg.symAddr 0) ctx (memcpyUninitSpec dq srcBs))
    (hchk1 : cfg.checkCall (some 1) 2 1 (CallSig.c 2 1 48) false (cfg.symSimdSig 1).1 0 = true)
    (hchk0 : cfg.checkCall (some 0) 3 1 (CallSig.c 3 1 0) false (cfg.symSimdSig 0).1 0 = true)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hne : fieldBs ≠ []) (hf_le : fieldBs.length ≤ cap_f) (hf63 : cap_f < 2 ^ 63)
    (hf_bd : ptr_f.toNat + cap_f ≤ 2 ^ 64)
    (hkey : encodeKey tag .lengthDelimited = [tagByte]) (htag : tag32.truncate 8 = tagByte)
    (hfit : curBs.length + (encodeBytesField tag fieldBs).length ≤ cap)
    (hout : curBs ++ encodeBytesField tag fieldBs = outFull)
    (hb1 : ir.blocks[b1]? = some (msgBytesBlk1 3 ptrOff d1 b2 [11, 6, 9, 2]))
    (hb2 : ir.blocks[b2]? = some (msgBytesBlk2 4 tag32 d2 b3 [24, 4, 22, 21] [24, 21, 22, 4]))
    (hb3 : ir.blocks[b3]? = some (msgBytesBlk3 4 retB [3]))
    (hret : ir.blocks[retB]? = some msgRetBlk)
    (hpack : ∀ rv : BitVec 64,
      (ptsTo (msgPtr + ptrOff) dq (leBytes64 ptr_f) ∗ VecBody block ptr_f dq cap_f fieldBs ∗
        otherFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) ⊢ post [.i64 rv]) :
    (□ ctx ∗ ptsTo (msgPtr + ptrOff) dq (leBytes64 ptr_f) ∗ VecBody block ptr_f dq cap_f fieldBs ∗
      otherFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
    wpBlock onExit cfg ir ab post b1
      [.i64 vecPtr, .i64 msgPtr, .i64 (BitVec.ofNat 64 fieldBs.length)] post := by
  have ⟨_, hc63, _, hbbd⟩ := hvf
  rcases bytesField_split hkey hne (curBs := curBs) (rem := 0) (cap := cap) (by omega) with
    ⟨hpos, henc, hfit_s⟩
  iStart as [#hctx [hfP [hfB [hoth hvec]]]]
  msg_bytes_body_steps hb1, hb2, hb3, curBs, tagByte, fieldBs, ptr_f, cap_f,
    hpos, hf_le, hf63, hfB, rv3
  iApply (wpBlock_step hret)
  unfold msgRetBlk
  wp_steps
  wp_ret_raw
  have hout_eq : midBs ++ fieldBs = outFull := by
    simp only [midBs, henc, List.append_assoc] at hout ⊢
    exact hout
  rw [hout_eq]
  iApply (hpack rv3)
  iFrame!

/-- Final bytes-field combinator when length is already in register (`Auth.macKey`, `EpochDir.prev`). -/
public theorem msgBytes4RegRet_wp {ptr_f ptrOff : BitVec 64} {outFull : List (BitVec 8)}
    {cap_f : Nat} {b0 retB : BlockId} (otherFields : SepProp) (rv : BitVec 64)
    (hvarint : ∀ val cur, AbiCallOk onExit (cfg.symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur))
    (hmemcpy : ∀ srcBs, AbiCallOk onExit (cfg.symAddr 0) ctx (memcpyUninitSpec dq srcBs))
    (hchk1 : cfg.checkCall (some 1) 2 1 (CallSig.c 2 1 48) false (cfg.symSimdSig 1).1 0 = true)
    (hchk0 : cfg.checkCall (some 0) 3 1 (CallSig.c 3 1 0) false (cfg.symSimdSig 0).1 0 = true)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hf_le : fieldBs.length ≤ cap_f) (hf63 : cap_f < 2 ^ 63)
    (hf_bd : ptr_f.toNat + cap_f ≤ 2 ^ 64)
    (hkey : encodeKey tag .lengthDelimited = [tagByte]) (htag : tag32.truncate 8 = tagByte)
    (hfit : curBs.length + (encodeBytesField tag fieldBs).length ≤ cap)
    (hout : curBs ++ encodeBytesField tag fieldBs = outFull)
    (hb0 : ir.blocks[b0]? = some (msgBytes4RegBlk0 retB b1))
    (hb1 : ir.blocks[b1]? = some (msgBytesBlk1 3 ptrOff d1 b2 [11, 6, 9, 2]))
    (hb2 : ir.blocks[b2]? = some (msgBytesBlk2 4 tag32 d2 b3 [24, 4, 22, 21] [24, 21, 22, 4]))
    (hb3 : ir.blocks[b3]? = some (msgBytesBlk3 4 retB [3]))
    (hret : ir.blocks[retB]? = some msgRetBlk)
    (hpack : ∀ rv' : BitVec 64,
      (ptsTo (msgPtr + ptrOff) dq (leBytes64 ptr_f) ∗ VecBody block ptr_f dq cap_f fieldBs ∗
        otherFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) ⊢ post [.i64 rv']) :
    (□ ctx ∗ ptsTo (msgPtr + ptrOff) dq (leBytes64 ptr_f) ∗ VecBody block ptr_f dq cap_f fieldBs ∗
      otherFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
    wpBlock onExit cfg ir ab post b0
      [.i64 (BitVec.ofNat 64 fieldBs.length), .i64 rv, .i64 vecPtr, .i64 msgPtr] post := by
  iStart as [#hctx [hfP [hfB [hoth hvec]]]]
  iApply (wpBlock_step hb0)
  unfold msgBytes4RegBlk0
  wp_steps
  wp_branch hf0
  · have hnil : fieldBs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hf0)
    rw [hnil, encodeBytesField_nil, List.append_nil] at hout
    iApply (wpBlock_step hret)
    unfold msgRetBlk
    wp_steps
    wp_ret_raw
    rw [hout]
    iApply (hpack rv)
    iFrame!
  · have hne : fieldBs ≠ [] := fun h => by simp [h] at hf0
    iApply (msgBytes4BodyRet_wp otherFields hvarint hmemcpy hchk1 hchk0 hvf hne hf_le hf63 hf_bd
      hkey htag hfit hout hb1 hb2 hb3 hret hpack)
    iFrame!

/-- Final bytes-field combinator loading length from `SpqrByteVecOwn` (`Ek.ct1`, `Ct1.ct1`). -/
public theorem msgBytes4Ret_wp {fieldOff : BitVec 64} {outFull : List (BitVec 8)}
    {b0 retB : BlockId} (otherFields : SepProp) (rv : BitVec 64)
    (hvarint : ∀ val cur, AbiCallOk onExit (cfg.symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur))
    (hmemcpy : ∀ srcBs, AbiCallOk onExit (cfg.symAddr 0) ctx (memcpyUninitSpec dq srcBs))
    (hchk1 : cfg.checkCall (some 1) 2 1 (CallSig.c 2 1 48) false (cfg.symSimdSig 1).1 0 = true)
    (hchk0 : cfg.checkCall (some 0) 3 1 (CallSig.c 3 1 0) false (cfg.symSimdSig 0).1 0 = true)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hkey : encodeKey tag .lengthDelimited = [tagByte]) (htag : tag32.truncate 8 = tagByte)
    (hfit : curBs.length + (encodeBytesField tag fieldBs).length ≤ cap)
    (hout : curBs ++ encodeBytesField tag fieldBs = outFull)
    (hb0 : ir.blocks[b0]? = some (msgBytes4HdrBlk0 (fieldOff + 16#64) retB b1))
    (hb1 : ir.blocks[b1]? = some (msgBytesBlk1 3 (fieldOff + 8#64) d1 b2 [11, 6, 9, 2]))
    (hb2 : ir.blocks[b2]? = some (msgBytesBlk2 4 tag32 d2 b3 [24, 4, 22, 21] [24, 21, 22, 4]))
    (hb3 : ir.blocks[b3]? = some (msgBytesBlk3 4 retB [3]))
    (hret : ir.blocks[retB]? = some msgRetBlk)
    (hpack : ∀ rv' : BitVec 64,
      (SpqrByteVecOwn block (msgPtr + fieldOff) dq fieldBs ∗ otherFields ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap outFull) ⊢ post [.i64 rv']) :
    (□ ctx ∗ SpqrByteVecOwn block (msgPtr + fieldOff) dq fieldBs ∗ otherFields ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
    wpBlock onExit cfg ir ab post b0 [.i64 msgPtr, .i64 rv, .i64 vecPtr] post := by
  have hoff8 : msgPtr + fieldOff + 8#64 = msgPtr + (fieldOff + 8#64) := by rw [BitVec.add_assoc]
  have hoff16 : msgPtr + fieldOff + 16#64 = msgPtr + (fieldOff + 16#64) := by rw [BitVec.add_assoc]
  iStart as [#hctx [hf [hoth hvec]]]
  iDestruct (vecOwn_open block (msgPtr + fieldOff) dq fieldBs)
    with [hf] as ⟨%cap_f, %ptr_f, %hp_f, hfC, hfP, hfL, hfB⟩
  have ⟨_, hf_le, hf63, _, hf_bd⟩ := hp_f
  rw [hoff8, hoff16]
  iApply (wpBlock_step hb0)
  unfold msgBytes4HdrBlk0
  wp_steps
  wp_branch hf0
  · have hnil : fieldBs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hf0)
    rw [hnil, encodeBytesField_nil, List.append_nil] at hout
    rw [← hoff8, ← hoff16]
    iDestruct (vecOwn_close block (msgPtr + fieldOff) ptr_f dq cap_f fieldBs hp_f)
      with [hfC hfP hfL hfB] as hf
    iApply (wpBlock_step hret)
    unfold msgRetBlk
    wp_steps
    wp_ret_raw
    rw [hout]
    iApply (hpack rv)
    iFrame!
  · have hne : fieldBs ≠ [] := fun h => by simp [h] at hf0
    have hpack' : ∀ rv' : BitVec 64,
        (ptsTo (msgPtr + (fieldOff + 8#64)) dq (leBytes64 ptr_f) ∗ VecBody block ptr_f dq cap_f fieldBs ∗
          (ptsTo (msgPtr + fieldOff) dq (leBytes64 (BitVec.ofNat 64 cap_f)) ∗
           ptsTo (msgPtr + (fieldOff + 16#64)) dq (leBytes64 (BitVec.ofNat 64 fieldBs.length)) ∗
           otherFields) ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) ⊢ post [.i64 rv'] := by
      intro rv'
      iStart as [hfP [hfB [[hfC [hfL hoth]] hvec]]]
      rw [← hoff8, ← hoff16]
      iDestruct (vecOwn_close block (msgPtr + fieldOff) ptr_f dq cap_f fieldBs hp_f)
        with [hfC hfP hfL hfB] as hf
      iApply (hpack rv')
      iFrame!
    iApply (msgBytes4BodyRet_wp
      (ptsTo (msgPtr + fieldOff) dq (leBytes64 (BitVec.ofNat 64 cap_f)) ∗
       ptsTo (msgPtr + (fieldOff + 16#64)) dq (leBytes64 (BitVec.ofNat 64 fieldBs.length)) ∗
       otherFields)
      hvarint hmemcpy hchk1 hchk0 hvf hne hf_le hf63 hf_bd hkey htag hfit hout hb1 hb2 hb3 hret hpack')
    iFrame!

/-- Shared non-empty 6-param first bytes-field body (`Auth.rootKey` B5..B7, `EpochDir.next` B8..B10). -/
public theorem msgBytes6Body_wp {ptr_f f2Len : BitVec 64} {nextBs : List (BitVec 8)}
    {cap_f rem : Nat} {nextB : BlockId} (otherFields : SepProp)
    (hvarint : ∀ val cur, AbiCallOk onExit (cfg.symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur))
    (hmemcpy : ∀ srcBs, AbiCallOk onExit (cfg.symAddr 0) ctx (memcpyUninitSpec dq srcBs))
    (hchk1 : cfg.checkCall (some 1) 2 1 (CallSig.c 2 1 48) false (cfg.symSimdSig 1).1 0 = true)
    (hchk0 : cfg.checkCall (some 0) 3 1 (CallSig.c 3 1 0) false (cfg.symSimdSig 0).1 0 = true)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hne : fieldBs ≠ []) (hf_le : fieldBs.length ≤ cap_f) (hf63 : cap_f < 2 ^ 63)
    (hf_bd : ptr_f.toNat + cap_f ≤ 2 ^ 64)
    (hkey : encodeKey tag .lengthDelimited = [tagByte]) (htag : tag32.truncate 8 = tagByte)
    (hfit : curBs.length + (encodeBytesField tag fieldBs).length + rem ≤ cap)
    (hnext : curBs ++ encodeBytesField tag fieldBs = nextBs)
    (hb1 : ir.blocks[b1]? = some (msgBytesBlk1 4 0x8#64 d1 b2 [12, 6, 10, 2, 9, 11]))
    (hb2 : ir.blocks[b2]? = some (msgBytesBlk2 6 tag32 d2 b3 [26, 4, 24, 23, 22, 21] [26, 23, 24, 4, 22, 21]))
    (hb3 : ir.blocks[b3]? = some (msgBytesBlk3 6 nextB [13, 3, 17, 12]))
    (hcont : ∀ rv' : BitVec 64,
      (□ ctx ∗ ptsTo (msgPtr + 8#64) dq (leBytes64 ptr_f) ∗ VecBody block ptr_f dq cap_f fieldBs ∗
        otherFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap nextBs) ⊢
      wpBlock onExit cfg ir ab post nextB
        [.i64 f2Len, .i64 rv', .i64 vecPtr, .i64 msgPtr] post) :
    (□ ctx ∗ ptsTo (msgPtr + 8#64) dq (leBytes64 ptr_f) ∗ VecBody block ptr_f dq cap_f fieldBs ∗
      otherFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
    wpBlock onExit cfg ir ab post b1
      [.i64 vecPtr, .i64 msgPtr, .i64 (BitVec.ofNat 64 fieldBs.length), .i64 f2Len] post := by
  have ⟨_, hc63, _, hbbd⟩ := hvf
  rcases bytesField_split hkey hne hfit with ⟨hpos, henc, hfit_s⟩
  iStart as [#hctx [hfP [hfB [hoth hvec]]]]
  msg_bytes_body_steps hb1, hb2, hb3, curBs, tagByte, fieldBs, ptr_f, cap_f,
    hpos, hf_le, hf63, hfB, rv3
  have hnext_eq : midBs ++ fieldBs = nextBs := by
    simp only [midBs, ← hnext, henc, List.append_assoc]
  rw [hnext_eq]
  iApply (hcont rv3)
  iFrame!

/-- Shared 5-param non-final bytes-field combinator (`Ek.dk`, `Ct1.hdr`, `Ct1.es`). -/
public theorem msgBytes5_wp {fieldOff : BitVec 64} {nextBs : List (BitVec 8)}
    {rem : Nat} {b0 nextB : BlockId} {swap : Bool}
    (otherFields : SepProp) (rv : BitVec 64)
    (hvarint : ∀ val cur, AbiCallOk onExit (cfg.symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur))
    (hmemcpy : ∀ srcBs, AbiCallOk onExit (cfg.symAddr 0) ctx (memcpyUninitSpec dq srcBs))
    (hchk1 : cfg.checkCall (some 1) 2 1 (CallSig.c 2 1 48) false (cfg.symSimdSig 1).1 0 = true)
    (hchk0 : cfg.checkCall (some 0) 3 1 (CallSig.c 3 1 0) false (cfg.symSimdSig 0).1 0 = true)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hkey : encodeKey tag .lengthDelimited = [tagByte]) (htag : tag32.truncate 8 = tagByte)
    (hfit : curBs.length + (encodeBytesField tag fieldBs).length + rem ≤ cap)
    (hnext : curBs ++ encodeBytesField tag fieldBs = nextBs)
    (hb0 : ir.blocks[b0]? = some (msgBytes5Blk0 (fieldOff + 16#64) nextB b1 swap))
    (hb1 : ir.blocks[b1]? = some (msgBytesBlk1 3 (fieldOff + 8#64) d1 b2 [11, 6, 9, 2, 10]))
    (hb2 : ir.blocks[b2]? = some (msgBytesBlk2 5 tag32 d2 b3 [25, 4, 23, 22, 21] [25, 22, 23, 4, 21]))
    (hb3 : ir.blocks[b3]? = some (msgBytesBlk3 5 nextB (if swap then [12, 3, 16] else [12, 16, 3])))
    (hcont : ∀ rv' : BitVec 64,
      (□ ctx ∗ SpqrByteVecOwn block (msgPtr + fieldOff) dq fieldBs ∗ otherFields ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap nextBs) ⊢
      wpBlock onExit cfg ir ab post nextB
        (if swap then [.i64 msgPtr, .i64 rv', .i64 vecPtr]
         else [.i64 msgPtr, .i64 vecPtr, .i64 rv']) post) :
    (□ ctx ∗ SpqrByteVecOwn block (msgPtr + fieldOff) dq fieldBs ∗ otherFields ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
    wpBlock onExit cfg ir ab post b0 [.i64 msgPtr, .i64 vecPtr, .i64 rv] post := by
  have ⟨_, hc63, _, hbbd⟩ := hvf
  have hoff8 : msgPtr + fieldOff + 8#64 = msgPtr + (fieldOff + 8#64) := by rw [BitVec.add_assoc]
  have hoff16 : msgPtr + fieldOff + 16#64 = msgPtr + (fieldOff + 16#64) := by rw [BitVec.add_assoc]
  iStart as [#hctx [hf [hoth hvec]]]
  iDestruct (vecOwn_open block (msgPtr + fieldOff) dq fieldBs)
    with [hf] as ⟨%cap_f, %ptr_f, %hp_f, hfC, hfP, hfL, hfB⟩
  have ⟨_, hf_le, hf63, _, _⟩ := hp_f
  rw [hoff8, hoff16]
  iApply (wpBlock_step hb0)
  unfold msgBytes5Blk0
  wp_steps
  wp_branch hf0
  · have hnil : fieldBs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hf0)
    rw [hnil, encodeBytesField_nil, List.append_nil] at hnext
    rw [← hoff8, ← hoff16]
    iDestruct (vecOwn_close block (msgPtr + fieldOff) ptr_f dq cap_f fieldBs hp_f)
      with [hfC hfP hfL hfB] as hf
    rw [hnext]
    cases swap <;> (iApply (hcont rv); iFrame!)
  · have hne : fieldBs ≠ [] := fun h => by simp [h] at hf0
    rcases bytesField_split hkey hne hfit with ⟨hpos, henc, hfit_s⟩
    msg_bytes_body_steps hb1, hb2, hb3, curBs, tagByte, fieldBs, ptr_f, cap_f,
      hpos, hf_le, hf63, hfB, rv3
    rw [← hoff8, ← hoff16]
    iDestruct (vecOwn_close block (msgPtr + fieldOff) ptr_f dq cap_f fieldBs hp_f)
      with [hfC hfP hfL hfB_new] as hf
    have hnext_eq : midBs ++ fieldBs = nextBs := by
      simp only [midBs, ← hnext, henc, List.append_assoc]
    rw [hnext_eq]
    cases swap <;> (iApply (hcont rv3); iFrame!)

end BytesFieldComb

/-- Shared unchunked message prefix (`B0..B5`: tag `0x0a`, `encoded_len`, `epoch`, `Option<Auth>`)
across `EkSentCt1Received::encode` and `Ct1Sent::encode`. -/
public theorem msgUcPrefix_wp {authOff epochOff : BitVec 64} {msgOwn restFields : SepProp}
    {epoch : BitVec 64} {auth : Option ProtoAuthenticator}
    {bs : List (BitVec 8)} {rawLen remLen : Nat} {d0 d2 : BlockId}
    (henc_len : AbiCallOk onExit (cfg.symAddr 4) ctx (prostEncodedLenSpec msgPtr msgOwn rawLen 16))
    (hvarint : ∀ val cur, AbiCallOk onExit (cfg.symAddr 1) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap cur))
    (hauth : ∀ (a : ProtoAuthenticator) (cur : List (BitVec 8)),
      AbiCallOk onExit (cfg.symAddr 2) ctx
        (prostMsgEncodeFixedTagCapSpec (msgPtr + authOff) vecPtr bufPtr
          (ProtoAuthenticatorOwn block (msgPtr + authOff) dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap cur 112))
    (hchk4 : cfg.checkCall (some 4) 1 1 (CallSig.c 1 1 16) false (cfg.symSimdSig 4).1 0 = true)
    (hchk1 : cfg.checkCall (some 1) 2 1 (CallSig.c 2 1 48) false (cfg.symSimdSig 1).1 0 = true)
    (hchk2 : cfg.checkCall (some 2) 2 1 (CallSig.c 2 1 112) false (cfg.symSimdSig 2).1 0 = true)
    (hopen : msgOwn ⊢ restFields ∗ OptProtoAuthenticatorOwn block (msgPtr + authOff) dq auth ∗
      ptsToU64 (msgPtr + epochOff) dq epoch)
    (hraw_le : rawLen ≤ cap)
    (hfit : bs.length + 1 + (encodeVarint (BitVec.ofNat 64 rawLen)).length +
      (encodeUint64Field 1#32 epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth).length + remLen ≤ cap)
    (hb0 : ir.blocks[0]? = some (msgUcBlk0 d0))
    (hb1 : ir.blocks[1]? = some (msgUcBlk1 epochOff))
    (hb2 : ir.blocks[2]? = some (msgUcBlk2 d2))
    (hb3 : ir.blocks[3]? = some msgUcBlk3)
    (hb4 : ir.blocks[4]? = some (msgUcBlk4 authOff))
    (hb5 : ir.blocks[5]? = some msgUcBlk5)
    (hcont : VecCapFacts vecPtr bufPtr cap → ∀ (rv : BitVec 64),
      (□ ctx ∗ restFields ∗ OptProtoAuthenticatorOwn block (msgPtr + authOff) dq auth ∗
        ptsToU64 (msgPtr + epochOff) dq epoch ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap
          ((((bs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 rawLen)) ++
            encodeUint64Field 1#32 epoch) ++
            encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth)) ⊢
      wpBlock onExit cfg ir ab post 6 [.i64 msgPtr, .i64 vecPtr, .i64 rv] post) :
    (□ ctx ∗ msgOwn ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) ⊢
    wpBlock onExit cfg ir ab post 0 [.i64 msgPtr, .i64 vecPtr] post := by
  have hvpos_raw := encodeVarint_len_pos (BitVec.ofNat 64 rawLen)
  let bs1 := bs ++ [0x0a#8]
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 rawLen)
  let bs3 := bs2 ++ encodeUint64Field 1#32 epoch
  let bs4 := bs3 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 auth
  iStart as [#hctx [hmsg hvec]]
  iDestruct (vecCap_open (by omega)) with [hvec] as [%hpv [hvCap [hvBuf [hvLen [hbuf hu]]]]]
  rcases hpv with ⟨hvf, hle0⟩
  have ⟨_, hc63, _, hbbd⟩ := hvf
  msg_push_u8 hb0, msgUcBlk0, hb1, msgUcBlk1, bs, 0x0a#8
  wp_call (encLenV2Spec msgPtr msgOwn rawLen 16)
  iSplit
  · iApply (fnSpecAt_encLen henc_len)
    iExact #hctx
  iSplitL [hmsg]
  · dsimp only [encLenV2Spec, CallSpec.fn1]
    iFrame!
  dsimp only [encLenV2Spec, CallSpec.fn1, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %rvLen [%hrvLen hmsg]
  subst rvLen
  wp_steps
  uc_call_varint (BitVec.ofNat 64 rawLen), bs1, rv1,
    (dsimp only [bs1]; simp only [List.length_append, List.length_singleton]; omega)
  iDestruct (hopen) with [hmsg] as [hrest [hauthO hepoch]]
  have hB4 : (□ ctx ∗ restFields ∗ OptProtoAuthenticatorOwn block (msgPtr + authOff) dq auth ∗
        ptsToU64 (msgPtr + epochOff) dq epoch ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ⊢
      wpBlock onExit cfg ir ab post 4 [.i64 msgPtr, .i64 vecPtr] post := by
    iStart as [#hctx [hrest [hauthO [hepoch hvec]]]]
    cases hu_auth : auth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]
      iDestruct hauthO as ⟨%tail, %htail, hniche, htailP⟩
      iDestruct (ptsToU64_open (msgPtr + authOff) dq vecNoneNicheWord) with [hniche] as hniche
      iApply (wpBlock_step hb4)
      unfold msgUcBlk4
      wp_steps
      iDestruct (ptsToU64_close (msgPtr + authOff) dq vecNoneNicheWord) with [hniche] as hniche
      wp_branch heq
      · rw [show bs3 = bs4 by dsimp only [bs4]; rw [hu_auth]; simp [encodeOptMessage]]
        iApply (hcont hvf (msgPtr + authOff))
        dsimp only [bs4, bs3, bs2, bs1]
        rw [hu_auth]
        dsimp only [OptProtoAuthenticatorOwn]
        iFrame!
        iExists tail
        iFrame!
      · exact False.elim (absurd cmn1_niche_eq_true (by simp [heq]))
    | some a =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
      iDestruct hauthO as [%ha48 [hrk hmk]]
      iDestruct (vecOwn_open block (msgPtr + authOff) dq a.rootKey)
        with [hrk] as ⟨%cap_r, %ptr_r, %hpr, hrC, hrP, hrL, hrB⟩
      iApply (wpBlock_step hb4)
      unfold msgUcBlk4
      wp_steps
      wp_branch heq
      · exact False.elim (cmn1_ofNat_eq_false hpr.2.2.1 heq)
      iDestruct (vecOwn_close block (msgPtr + authOff) ptr_r dq cap_r a.rootKey hpr)
        with [hrC hrP hrL hrB] as hrk
      iApply (wpBlock_step hb5)
      unfold msgUcBlk5
      wp_steps
      wp_call (msgEncodeFixedV2Spec (msgPtr + authOff) vecPtr bufPtr
        (ProtoAuthenticatorOwn block (msgPtr + authOff) dq a)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs3 112)
      iSplit
      · iApply (fnSpecAt_msgEncodeFixed (hauth a bs3))
        iExact #hctx
      iSplitL [hrk hmk hvec]
      · dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2, ProtoAuthenticatorOwn]
        iFrame!
        rw [hu_auth] at hfit
        dsimp only [bs3, bs2, bs1, encodeOptMessage] at hfit ⊢
        simp only [List.length_append, List.length_singleton]
        omega
      dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2]
      iIntros %rvA [hauthA hvec]
      wp_steps
      wp_jump
      rw [show bs3 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a = bs4 by
        dsimp only [bs4]; rw [hu_auth]; rfl]
      iApply (hcont hvf rvA)
      dsimp only [bs4, bs3, bs2, bs1]
      rw [hu_auth]
      dsimp only [OptProtoAuthenticatorOwn]
      iFrame!
  iDestruct (ptsToU64_open (msgPtr + epochOff) dq epoch) with [hepoch] as hepoch
  wp_steps
  iDestruct (ptsToU64_close (msgPtr + epochOff) dq epoch) with [hepoch] as hepoch
  wp_branch hep0
  · have he0 : epoch = 0#64 := by simpa using hep0
    rw [show bs1 ++ encodeVarint (BitVec.ofNat 64 rawLen) = bs3 by
      dsimp only [bs3, bs2]; rw [he0]; simp [encodeUint64Field]]
    iApply (hB4)
    iFrame!
  · have hkey1v : encodeKey 1#32 .varint = [0x08#8] := by decide
    have henc_ep : encodeUint64Field 1#32 epoch = [0x08#8] ++ encodeVarint epoch := by
      simp [encodeUint64Field, hep0, hkey1v]
    have hvpos_ep := encodeVarint_len_pos epoch
    have hfit_ep : bs2.length + 1 + (encodeVarint epoch).length ≤ cap := by
      dsimp only [bs2, bs1]
      rw [henc_ep] at hfit
      simp only [List.length_append, List.length_singleton] at hfit ⊢
      omega
    iDestruct (vecCap_open (bs := bs2) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    msg_push_u8 hb2, msgUcBlk2, hb3, msgUcBlk3, bs2, 0x08#8
    uc_call_varint epoch, (bs2 ++ [0x08#8]), rvE, skip
    wp_steps
    wp_jump
    rw [show (bs2 ++ [0x08#8]) ++ encodeVarint epoch = bs3 by
      dsimp only [bs3]; rw [henc_ep, List.append_assoc]]
    iApply (hB4)
    iFrame!

end BytesComb

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
