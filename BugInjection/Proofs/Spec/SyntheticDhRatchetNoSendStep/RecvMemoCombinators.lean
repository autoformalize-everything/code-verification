/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvDagData
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.KyberEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common.RealDagTermKit

/-!
# Real-Primitive Symbolic-SPQR Safe-Memo Combinators (`RecvMemoCombinators.lean`)

Defines `SafeEntryFor`, `SafeMemoFor`, and `TermAtFor` over the 181-node concrete DAG in
`RecvDagData` for any `RealPrimsMatch interp` (`real = true`), parametric over all
`S : OpaqueSymbolSemantics`, and proves `not_memoCollisionOn_of_safeMemoFor`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost VisEntry
   gamma' gamma assumedInjective storedStates storedSecrets
   principalTerms plaintextTerms prefixTerms trWireBytes MemoCollisionOn)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast aesCbcEncryptFast x25519PubBytesFast x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.Common.RealDagTermKit
  (notAnyAi_of_noAiSuffix notAnyAi_of_noStrictAiSuffix not_memoCollisionOn_of_dag3Way_split)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagDefs
  (DagOp dagPairwiseOk dagPairwiseOk_eq_of_ai)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
  (dagSize opOf bytesOf shapeOf anchorSfx
   zero32Id seed0Id wmkInfo1Id wmkInfo2Id wmkInfo3Id mi0Id
   zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId)

/-! ## Real-Primitive Node Values & Kernel-Certified 181-Node DAG Checks -/

def realZPrk : HwBytes := hmacSha256Fast (bytesOf zero32Id) (bytesOf seed0Id)
def realZCkey : HwBytes := hmacSha256Fast realZPrk (bytesOf wmkInfo1Id)
def realZWmki2 : HwBytes := realZCkey ++ bytesOf wmkInfo2Id
def realZMkey : HwBytes := hmacSha256Fast realZPrk realZWmki2
def realZWmki3 : HwBytes := realZMkey ++ bytesOf wmkInfo3Id
def realZIv : HwBytes := hmacSha256Fast realZPrk realZWmki3
def realZFmac : HwBytes := hmacSha256Fast realZMkey (bytesOf mi0Id)
def realZMac : HwBytes := realZFmac.take 8

def bytesOfReal (id : Nat) : HwBytes :=
  if id == zPrkId then realZPrk
  else if id == zCkeyId then realZCkey
  else if id == zWmki2Id then realZWmki2
  else if id == zMkeyId then realZMkey
  else if id == zWmki3Id then realZWmki3
  else if id == zIvId then realZIv
  else if id == zFmacId then realZFmac
  else if id == zMacId then realZMac
  else bytesOf id

def bOfFor (_real : Bool) : Nat → HwBytes := bytesOfReal

theorem bOfFor_eq_bytesOf (real : Bool) {id : Nat} (hid : id < zPrkId) :
    bOfFor real id = bytesOf id := by
  have hne : ∀ k, zPrkId ≤ k → (id == k) = false := fun k hk => beq_false_of_ne (by omega)
  unfold bOfFor bytesOfReal
  simp [hne zPrkId (by decide), hne zCkeyId (by decide), hne zWmki2Id (by decide),
    hne zMkeyId (by decide), hne zWmki3Id (by decide), hne zIvId (by decide),
    hne zFmacId (by decide), hne zMacId (by decide)]

def InterpMode (real : Bool) (interp : ExternInterpretation) : Prop :=
  if real then RealPrimsMatch interp else False

def dagOpRealBytesOk (bOf : Nat → HwBytes) (id : Nat) (op : DagOp) (v : HwBytes) : Bool :=
  match op with
  | .lit bs => bs == v
  | .rand _ sz => decide (0 < sz)
  | .concat l r => decide (l < id) && decide (r < id) && (bOf l ++ bOf r == v)
  | .dhPk sk =>
    decide (sk < id) && Nat.beq (bOf sk).length 32 && (x25519PubBytesFast (bOf sk) == v)
  | .dh pk sk =>
    decide (pk < id) && decide (sk < id) &&
      Nat.beq (bOf sk).length 32 && Nat.beq (bOf pk).length 32 &&
      (x25519DhBytesFast (bOf sk) (bOf pk) == v)
  | .kdf salt ikm =>
    decide (salt < id) && decide (ikm < id) &&
      (hmacSha256Fast (bOf salt) (bOf ikm) == v)
  | .trunc8 inp => decide (inp < id) && ((bOf inp).take 8 == v)
  | .symEncPt key iv _ pt =>
    decide (key < id) && decide (iv < id) &&
      Nat.beq (bOf key).length 32 && decide (16 ≤ (bOf iv).length) &&
      (aesCbcEncryptFast (bOf key) (bOf iv) pt == v)
  | .trWire ver rk cnt prev ct pq addr =>
    decide (rk < id) && decide (ct < id) && decide (pq < id) &&
      (trWireBytes addr DY.TrWire.canonicalVariation
        { version := ver.toNat, ratchetKey := bOf rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bOf ct } (bOf pq) == v)
  | .kemEncap pk ent =>
    decide (pk < id) && decide (ent < id) &&
      (bOf pk == compKyberPk) && (bOf ent == compKyberE0) && (compKyberCt0 == v)
  | .kemSS pk ent =>
    decide (pk < id) && decide (ent < id) &&
      (bOf pk == compKyberPk) && (bOf ent == compKyberE0) && (compKyberSs0 == v)

def dagRealNodeOkWith (bOf : Nat → HwBytes) (id : Nat) : Bool :=
  let op := opOf id
  let v := bOf id
  dagOpRealBytesOk bOf id op v &&
    (!op.isAI ||
      (!(v == dhAesPt0) &&
       !(decide (anchorSfx.length ≤ v.length) &&
         (v.drop (v.length - anchorSfx.length) == anchorSfx))))

abbrev dagRealNodeOk : Nat → Bool := dagRealNodeOkWith bytesOfReal

def withRealZ (f : (Nat → HwBytes) → Bool) : Bool :=
  forceListBV8 (hmacSha256Fast (bytesOf zero32Id) (bytesOf seed0Id)) fun zPrk =>
  forceListBV8 (hmacSha256Fast zPrk (bytesOf wmkInfo1Id)) fun zCkey =>
  forceListBV8 (zCkey ++ bytesOf wmkInfo2Id) fun zWmki2 =>
  forceListBV8 (hmacSha256Fast zPrk zWmki2) fun zMkey =>
  forceListBV8 (zMkey ++ bytesOf wmkInfo3Id) fun zWmki3 =>
  forceListBV8 (hmacSha256Fast zPrk zWmki3) fun zIv =>
  forceListBV8 (hmacSha256Fast zMkey (bytesOf mi0Id)) fun zFmac =>
  forceListBV8 (zFmac.take 8) fun zMac =>
    f (fun id =>
      if id == zPrkId then zPrk
      else if id == zCkeyId then zCkey
      else if id == zWmki2Id then zWmki2
      else if id == zMkeyId then zMkey
      else if id == zWmki3Id then zWmki3
      else if id == zIvId then zIv
      else if id == zFmacId then zFmac
      else if id == zMacId then zMac
      else bytesOf id)

theorem withRealZ_eq (f : (Nat → HwBytes) → Bool) :
    withRealZ f = f bytesOfReal := by
  unfold withRealZ bytesOfReal realZMac realZFmac realZIv realZWmki3 realZMkey realZWmki2
    realZCkey realZPrk
  simp only [forceListBV8_eq]

private theorem dagRealAllNodesOk_fast :
    withRealZ (fun bOf => (List.range dagSize).all (dagRealNodeOkWith bOf)) = true := by
  decide +kernel

theorem dagRealAllNodesOk : (List.range dagSize).all dagRealNodeOk = true := by
  have h := dagRealAllNodesOk_fast
  rwa [withRealZ_eq] at h

private theorem dagRealPairwiseNoCollide_fast :
    withRealZ (fun bOf => dagPairwiseOk dagSize opOf bOf) = true := by
  decide +kernel

theorem dagRealPairwiseNoCollide : dagPairwiseOk dagSize opOf bytesOfReal = true := by
  have h := dagRealPairwiseNoCollide_fast
  rwa [withRealZ_eq] at h

theorem dagRealNodeOk_of_id {id : Nat} (hid : id < dagSize) :
    dagRealNodeOk id = true :=
  List.all_eq_true.mp dagRealAllNodesOk id (List.mem_range.mpr hid)

theorem ai_not_pt_for (real : Bool) {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true) :
    bOfFor real id ≠ dhAesPt0 := by
  have hok := dagRealNodeOk_of_id hid
  unfold dagRealNodeOk dagRealNodeOkWith at hok
  simp only [Bool.and_eq_true, hai, Bool.not_true, Bool.false_or] at hok
  change bytesOfReal id ≠ dhAesPt0
  simpa using hok.2.1

theorem dagPairwiseOk_eq_of_ai_for (real : Bool)
    {i j : Nat} (hi : i < dagSize) (hj : j < dagSize)
    (hai : (opOf i).isAI = true ∨ (opOf j).isAI = true)
    (hbytes : bOfFor real i = bOfFor real j) : i = j :=
  dagPairwiseOk_eq_of_ai dagRealPairwiseNoCollide hi hj hai hbytes

/-! ## Mode-Parametric Suffix Checks, `SafeEntryFor`, `SafeMemoFor`, and `TermAtFor` -/

def notAnyAiNodeBytes (bs : HwBytes) : Bool :=
  (List.range dagSize).all fun id => !(opOf id).isAI || !(bs == bytesOf id)

def noAiSuffix (sfx : HwBytes) : Bool :=
  (List.range dagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length ≤ (bytesOf id).length) &&
        ((bytesOf id).drop ((bytesOf id).length - sfx.length) == sfx))

def noStrictAiSuffix (sfx : HwBytes) : Bool :=
  (List.range dagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length < (bytesOf id).length) &&
        ((bytesOf id).drop ((bytesOf id).length - sfx.length) == sfx))

def notAnyAiNodeBytesFor (real : Bool) (bs : HwBytes) : Bool :=
  (List.range dagSize).all fun id => !(opOf id).isAI || !(bs == bOfFor real id)

def noAiSuffixFor (real : Bool) (sfx : HwBytes) : Bool :=
  (List.range dagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length ≤ (bOfFor real id).length) &&
        ((bOfFor real id).drop ((bOfFor real id).length - sfx.length) == sfx))

def noStrictAiSuffixFor (real : Bool) (sfx : HwBytes) : Bool :=
  (List.range dagSize).all fun id =>
    !(opOf id).isAI ||
      !(decide (sfx.length < (bOfFor real id).length) &&
        ((bOfFor real id).drop ((bOfFor real id).length - sfx.length) == sfx))

theorem notAnyAiNodeBytesFor_ne {real : Bool} {bs : HwBytes}
    (h : notAnyAiNodeBytesFor real bs = true)
    {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true) :
    bs ≠ bOfFor real id := by
  have hall := List.all_eq_true.mp h id (List.mem_range.mpr hid)
  simp only [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne] at hall
  exact hall

theorem notAnyAiNodeBytesFor_of_noAiSuffixFor {real : Bool} {sfx bs : HwBytes}
    (h : noAiSuffixFor real sfx = true) (hsfx : sfx <:+ bs) :
    notAnyAiNodeBytesFor real bs = true :=
  notAnyAi_of_noAiSuffix h hsfx

theorem notAnyAiNodeBytesFor_of_noStrictAiSuffixFor {real : Bool} {sfx bs : HwBytes}
    (h : noStrictAiSuffixFor real sfx = true) (hlt : sfx.length < bs.length) (hsfx : sfx <:+ bs) :
    notAnyAiNodeBytesFor real bs = true :=
  notAnyAi_of_noStrictAiSuffix h hlt hsfx

def SafeEntryFor (real : Bool) (pts : List DY.Bytes) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2 = dhAesPt0) ∨
  (assumedInjective x.1 = false ∧ notAnyAiNodeBytesFor real x.2.2 = true) ∨
  (∃ id < dagSize, x.2.1 = shapeOf id ∧ x.2.2 = bOfFor real id ∧
    (assumedInjective x.1 = true → (opOf id).isAI = true))

def SafeMemoFor (real : Bool) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List DY.Bytes) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g t).memo, SafeEntryFor real pts x

def TermAtFor (real : Bool) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pts : List DY.Bytes)
    (t : DY.Bytes) (id : Nat) : Prop :=
  id < dagSize ∧
  (gamma' interp S g t).bytes = bOfFor real id ∧
  (gamma' interp S g t).shape = shapeOf id ∧
  SafeMemoFor real interp S g pts t

theorem safeMemo_of_termAtFor {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} (h : TermAtFor real interp S g pts t id) :
    SafeMemoFor real interp S g pts t :=
  h.2.2.2

theorem gamma_of_termAtFor {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} (h : TermAtFor real interp S g pts t id) :
    gamma interp S g t = bOfFor real id :=
  h.2.1

theorem termAtFor_congr {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t₁ t₂ : DY.Bytes} {id : Nat} (heq : t₁ = t₂)
    (h : TermAtFor real interp S g pts t₂ id) :
    TermAtFor real interp S g pts t₁ id :=
  heq ▸ h

theorem not_memoCollisionOn_of_safeMemoFor
    {real : Bool} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {pts newTerms : List DY.Bytes}
    (hpts : plaintextTerms vis = pts)
    (hsend : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
      SafeMemoFor real interp S g pts t)
    (hsts : ∀ ls ∈ storedStates r tr,
      SafeMemoFor real interp S g pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr, SafeMemoFor real interp S g pts t)
    (hpt_safe : ∀ t ∈ pts, SafeMemoFor real interp S g pts t)
    (hnew : ∀ t ∈ newTerms, SafeMemoFor real interp S g pts t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms [] :=
  not_memoCollisionOn_of_dag3Way_split
    (fun {_} hid hai {_} hpt heq => ai_not_pt_for real hid hai (heq.symm.trans hpt))
    (fun {_} hid hai {_} hni => notAnyAiNodeBytesFor_ne hni hid hai)
    (fun _ hi _ hj hai hb => dagPairwiseOk_eq_of_ai_for real hi hj hai hb)
    hpts hsend hsts hsec hpt_safe hnew

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
