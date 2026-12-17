/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliSatisfiable
public import Symbolic.Proofs.Tests.Refinement.Cli.Cheval26.Fixture -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Refinement.Cli.Cheval26.Session -- proof-setup: allow-public-import
import all Init.Data.Repr
import Symbolic.Proofs.Tests.Refinement.Cli.StdinGuard

/-!
# Non-Vacuity Witness: 7-Call `cheval26-weak-state` Trace

Extracts payloads from `Fixture.trace`, proves `ExternContractsHoldCli chevalInterp` and
`ProtocolSetupWF chevalRecords`, and shows that the CLI protocol environment (`initDirs`,
`ValidCall`, `CliTracesMoves`, `CoinSplit`, `CallsMatchSchedules`) admits the 7-call trace with
`PreKeyNoMatch` on the 7th call `call6`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Symbolic.Proofs.Tests.Refinement.Cli.Cheval26

open DY
open Arm64 (normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.X25519 (isLowOrderKey lowOrderUs leValue p25519)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Refinement (x25519PublicKeySymbol x25519AgreementSymbol x25519TorsionSymbol
  torsionShift aesCbcEncryptSymbol aesCbcDecryptSymbol ExternCryptoLawsHold)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession
  (Inputs CliRun Cmd PublicBundle filesOf partyDirs bundleDir coinsFile)
open Symbolic.BugInjection
open Symbolic.Proofs.Tests.Refinement.Cli
open Symbolic.Proofs.Tests.Refinement.Cli.StdinGuard

/-! ## Witness Payloads, Fast Hex Extraction, `chevalInterp`, and `chevalRecords` -/

abbrev cwSetup : PQXDHSpqrSetup := Fixture.setup
abbrev cwTrace : List MachineEvent := Fixture.trace
abbrev cwWho : List Participant := Fixture.who
abbrev cwOk : Nat → Bool := Fixture.ok

@[expose] def evBytes : MachineEvent → HwBytes
  | .recv b | .send b | .pt b | .accept b | .rng b | .leak b => b

@[expose] def traceAt : List MachineEvent → Nat → HwBytes
  | e :: _, 0 => evBytes e | _ :: tl, n + 1 => traceAt tl n | [], _ => []

@[expose] def traceEv (i : Nat) : HwBytes := traceAt cwTrace i

@[expose] def blob0 : HwBytes := traceEv 0
@[expose] def rngPieces0 : List HwBytes := ((cwTrace.drop 1).take 34).map evBytes
@[expose] def coins0 : HwBytes := rngPieces0.flatten
@[expose] def pt1 : HwBytes := traceEv 35
@[expose] def coins1 : HwBytes := traceEv 36
@[expose] def c1Out : HwBytes := traceEv 37
@[expose] def coins2 : HwBytes := traceEv 39
@[expose] def pt3 : HwBytes := traceEv 41
@[expose] def coins3 : HwBytes := List.replicate 64 0#8
@[expose] def c3Out : HwBytes := traceEv 42
@[expose] def rngPieces4 : List HwBytes := ((cwTrace.drop 44).take 34).map evBytes
@[expose] def coins4 : HwBytes := rngPieces4.flatten
@[expose] def pt5 : HwBytes := traceEv 78
@[expose] def coins5 : HwBytes := traceEv 79
@[expose] def c5Out : HwBytes := traceEv 80
@[expose] def c6In : HwBytes := traceEv 81
@[expose] def coins6 : HwBytes := traceEv 82
@[expose] def pt6Out : HwBytes := traceEv 83

section FastHex
open Lean Meta Elab Command

private theorem traceAt_zero (e : MachineEvent) (tl : List MachineEvent) : traceAt (e :: tl) 0 = evBytes e := rfl
private theorem traceAt_succ (e : MachineEvent) (tl : List MachineEvent) (n : Nat) :
    traceAt (e :: tl) (n + 1) = traceAt tl n := rfl
private theorem evBytes_recv (b : HwBytes) : evBytes (.recv b) = b := rfl
private theorem evBytes_send (b : HwBytes) : evBytes (.send b) = b := rfl
private theorem evBytes_pt (b : HwBytes) : evBytes (.pt b) = b := rfl
private theorem evBytes_accept (b : HwBytes) : evBytes (.accept b) = b := rfl
private theorem evBytes_rng (b : HwBytes) : evBytes (.rng b) = b := rfl
private def dropEv (n : Nat) (l : List MachineEvent) : List MachineEvent := l.drop n
private def takeMapEv (n : Nat) (l : List MachineEvent) : List HwBytes := (l.take n).map evBytes
private theorem dropEv_zero (l : List MachineEvent) : dropEv 0 l = l := rfl
private theorem dropEv_succ (e : MachineEvent) (tl : List MachineEvent) (n : Nat) :
    dropEv (n + 1) (e :: tl) = dropEv n tl := rfl
private theorem takeMapEv_zero (l : List MachineEvent) : takeMapEv 0 l = [] := rfl
private theorem takeMapEv_succ (b : HwBytes) (tl : List MachineEvent) (n : Nat) :
    takeMapEv (n + 1) (.rng b :: tl) = b :: takeMapEv n tl := rfl

private def hexBytesChars (cs : List Char) : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    (fun c => if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10) cs
private theorem hexBytes_eq_hexBytesChars (s : String) : hexBytes s = hexBytesChars s.toList := rfl

private meta def hexDigitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
private meta def parseHexStr (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexDigitVal a + hexDigitVal b) :: go rest | _ => []
  go s.toList
private meta def bv8Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
private meta def listBv8Ty : Expr := mkApp (mkConst ``List [0]) bv8Ty
private meta def mkTrans (ty a b c h1 h2 : Expr) : Expr :=
  mkAppN (mkConst ``Eq.trans [1]) #[ty, a, b, c, h1, h2]
private meta def mkCongr (ty1 ty2 a b fn h : Expr) : Expr :=
  mkAppN (mkConst ``congrArg [1, 1]) #[ty1, ty2, a, b, fn, h]
private meta partial def zetaAll : Expr → Expr
  | .letE _ _ v b _ => zetaAll (b.instantiate1 v) | .mdata _ b => zetaAll b | e => e
private meta partial def unpackListElems (e : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) :=
  match e with
  | .letE _ _ v b _ => unpackListElems (b.instantiate1 v) acc
  | .mdata _ b => unpackListElems b acc
  | _ => match e.getAppFnArgs with
    | (``List.cons, #[_, hd, tl]) => unpackListElems tl (acc.push (hd, tl))
    | (``List.nil, _) => pure acc
    | (fn, args) => throwError "unexpected list constructor {fn} ({args.size})"

private meta def mkRawEvProof (lhsExpr : Expr) (i : Nat) : MetaM (Expr × Expr × String) := do
  let some ci := (← getEnv).find? ``Fixture.trace | throwError "trace not found"
  let traceBody := zetaAll ci.value!
  let elems ← unpackListElems traceBody #[]
  let some (evExpr, tlAtI) := elems[i]? | throwError "trace[{i}] out of range"
  let (evCtor, #[hexApp]) := evExpr.getAppFnArgs | throwError "unexpected event {evExpr}"
  let (_, #[.lit (.strVal s)]) := hexApp.getAppFnArgs | throwError "unexpected hexApp"
  let evThm ← match evCtor with
    | ``MachineEvent.recv => pure ``evBytes_recv | ``MachineEvent.send => pure ``evBytes_send
    | ``MachineEvent.pt => pure ``evBytes_pt | ``MachineEvent.accept => pure ``evBytes_accept
    | ``MachineEvent.rng => pure ``evBytes_rng | _ => throwError "unexpected event ctor"
  let mut curTerm := mkApp2 (mkConst ``traceAt) traceBody (mkNatLit i)
  let mut curPrf := mkApp2 (mkConst ``Eq.refl [1]) listBv8Ty lhsExpr
  for k in [0:i] do
    let (hd, tl) := elems[k]!
    let rem := i - 1 - k
    let nextTerm := mkApp2 (mkConst ``traceAt) tl (mkNatLit rem)
    curPrf := mkTrans listBv8Ty lhsExpr curTerm nextTerm curPrf (mkApp3 (mkConst ``traceAt_succ) hd tl (mkNatLit rem))
    curTerm := nextTerm
  let evBytesTerm := mkApp (mkConst ``evBytes) evExpr
  curPrf := mkTrans listBv8Ty lhsExpr curTerm evBytesTerm curPrf (mkApp2 (mkConst ``traceAt_zero) evExpr tlAtI)
  pure (mkTrans listBv8Ty lhsExpr evBytesTerm hexApp curPrf (mkApp (mkConst evThm) hexApp), hexApp, s)

elab "def_raw_trace_ev " thmId:ident " : " lhsId:ident " := " idx:num : command => liftTermElabM do
  let lhsExpr := mkConst (← realizeGlobalConstNoOverloadWithInfo lhsId)
  let (eqEv, hexApp, _) ← mkRawEvProof lhsExpr idx.getNat
  addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ thmId.getId, levelParams := [],
    type := mkApp3 (mkConst ``Eq [1]) listBv8Ty lhsExpr hexApp, value := eqEv }

elab "def_fast_trace_ev " thmId:ident " : " lhsId:ident " := " idx:num : command => liftTermElabM do
  let lhsExpr := mkConst (← realizeGlobalConstNoOverloadWithInfo lhsId)
  let (eqEv, hexApp, s) ← mkRawEvProof lhsExpr idx.getNat
  let charTy := mkConst ``Char; let listCharTy := mkApp (mkConst ``List [0]) charTy
  let csExpr := s.toList.reverse.foldl (fun acc c => mkApp3 (mkConst ``List.cons [0]) charTy (toExpr c) acc)
    (mkApp (mkConst ``List.nil [0]) charTy)
  let bsExpr := (parseHexStr s).reverse.foldl (fun acc b =>
    mkApp3 (mkConst ``List.cons [0]) bv8Ty (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b.toNat)) acc)
    (mkApp (mkConst ``List.nil [0]) bv8Ty)
  let strExpr := mkStrLit s; let strTy := mkConst ``String
  let ofListCs := mkApp (mkConst ``String.ofList) csExpr; let toListFn := mkConst ``String.toList
  let toListEq := mkTrans listCharTy (mkApp toListFn strExpr) (mkApp toListFn ofListCs) csExpr
    (mkCongr strTy listCharTy strExpr ofListCs toListFn (mkApp2 (mkConst ``Eq.refl [1]) strTy strExpr))
    (mkApp (mkConst ``String.toList_ofList) csExpr)
  let hbcFn := mkConst ``hexBytesChars; let hbcCs := mkApp hbcFn csExpr
  let eqHex1 := mkTrans listBv8Ty hexApp (mkApp hbcFn (mkApp toListFn strExpr)) hbcCs
    (mkApp (mkConst ``hexBytes_eq_hexBytesChars) strExpr)
    (mkCongr listCharTy listBv8Ty (mkApp toListFn strExpr) csExpr hbcFn toListEq)
  let eqHexGo := mkTrans listBv8Ty hexApp hbcCs bsExpr eqHex1 (mkApp2 (mkConst ``Eq.refl [1]) listBv8Ty bsExpr)
  addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ thmId.getId, levelParams := [],
    type := mkApp3 (mkConst ``Eq [1]) listBv8Ty lhsExpr bsExpr,
    value := mkTrans listBv8Ty lhsExpr hexApp bsExpr eqEv eqHexGo }

elab "def_raw_rng_slice " thmId:ident " : " lhsId:ident " := " offStx:num lenStx:num : command => liftTermElabM do
  let off := offStx.getNat; let len := lenStx.getNat
  let lhsExpr := mkConst (← realizeGlobalConstNoOverloadWithInfo lhsId)
  let some ci := (← getEnv).find? ``Fixture.trace | throwError "trace not found"
  let traceBody := zetaAll ci.value!; let elems ← unpackListElems traceBody #[]
  let meTy := mkConst ``MachineEvent; let listMeTy := mkApp (mkConst ``List [0]) meTy
  let listHwTy := mkApp (mkConst ``List [0]) listBv8Ty
  let startDrop := mkApp2 (mkConst ``dropEv) (mkNatLit off) traceBody
  let mut curDrop := startDrop; let mut dropPrf := mkApp2 (mkConst ``Eq.refl [1]) listMeTy startDrop
  for k in [0:off] do
    let (hd, tl) := elems[k]!; let rem := off - 1 - k
    let nextDrop := mkApp2 (mkConst ``dropEv) (mkNatLit rem) tl
    dropPrf := mkTrans listMeTy startDrop curDrop nextDrop dropPrf (mkApp3 (mkConst ``dropEv_succ) hd tl (mkNatLit rem))
    curDrop := nextDrop
  let tlAtOff := if off == 0 then traceBody else elems[off - 1]!.2
  dropPrf := mkTrans listMeTy startDrop curDrop tlAtOff dropPrf (mkApp (mkConst ``dropEv_zero) tlAtOff)
  let tmFn := mkApp (mkConst ``takeMapEv) (mkNatLit len)
  let eq01 := mkTrans listHwTy lhsExpr (mkApp tmFn startDrop) (mkApp tmFn tlAtOff)
    (mkApp2 (mkConst ``Eq.refl [1]) listHwTy lhsExpr) (mkCongr listMeTy listHwTy startDrop tlAtOff tmFn dropPrf)
  let tlAtEnd := elems[off + len - 1]!.2
  let mut accTerm := mkApp (mkConst ``List.nil [0]) listBv8Ty
  let mut accLhs := mkApp2 (mkConst ``takeMapEv) (mkNatLit 0) tlAtEnd
  let mut accPrf := mkApp (mkConst ``takeMapEv_zero) tlAtEnd
  for j in (List.range len).reverse do
    let (evExpr, tlAfter) := elems[off + j]!
    let (_, #[hexApp]) := evExpr.getAppFnArgs | throwError "bad rng event"
    let rem := len - 1 - j
    let newLhs := mkApp2 (mkConst ``takeMapEv) (mkNatLit (rem + 1)) (mkApp3 (mkConst ``List.cons [0]) meTy evExpr tlAfter)
    let midTerm := mkApp3 (mkConst ``List.cons [0]) listBv8Ty hexApp accLhs
    let newTerm := mkApp3 (mkConst ``List.cons [0]) listBv8Ty hexApp accTerm
    accPrf := mkTrans listHwTy newLhs midTerm newTerm (mkApp3 (mkConst ``takeMapEv_succ) hexApp tlAfter (mkNatLit rem))
      (mkCongr listHwTy listHwTy accLhs accTerm (mkApp2 (mkConst ``List.cons [0]) listBv8Ty hexApp) accPrf)
    accLhs := newLhs; accTerm := newTerm
  addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ thmId.getId, levelParams := [],
    type := mkApp3 (mkConst ``Eq [1]) listHwTy lhsExpr accTerm,
    value := mkTrans listHwTy lhsExpr (mkApp tmFn tlAtOff) accTerm eq01 accPrf }

end FastHex

def_raw_trace_ev blob0_raw : blob0 := 0
def_raw_rng_slice rngPieces0_raw : rngPieces0 := 1 34
def_raw_trace_ev pt1_raw : pt1 := 35
def_raw_trace_ev coins1_raw : coins1 := 36
def_raw_trace_ev c1Out_raw : c1Out := 37
def_raw_trace_ev coins2_raw : coins2 := 39
def_raw_trace_ev pt3_raw : pt3 := 41
def_raw_trace_ev c3Out_raw : c3Out := 42
def_raw_rng_slice rngPieces4_raw : rngPieces4 := 44 34
def_raw_trace_ev pt5_raw : pt5 := 78
def_raw_trace_ev coins5_raw : coins5 := 79
def_raw_trace_ev c5Out_raw : c5Out := 80
def_raw_trace_ev c6In_raw : c6In := 81
def_raw_trace_ev coins6_raw : coins6 := 82
def_raw_trace_ev pt6Out_raw : pt6Out := 83

def_fast_trace_ev blob0_val : blob0 := 0
def_fast_trace_ev c1Out_val : c1Out := 37
def_fast_trace_ev c3Out_val : c3Out := 42
def_fast_trace_ev c5Out_val : c5Out := 80
def_fast_trace_ev c6In_val : c6In := 81

@[expose] def s1 : HwBytes := slice c1Out 75 143
@[expose] def s3 : HwBytes := slice c3Out 75 143
@[expose] def s5 : HwBytes := slice c5Out 75 143
@[expose] def pkSpk : HwBytes := slice blob0 47 32
@[expose] def pkBob : HwBytes := slice blob0 1781 32
@[expose] def c6BaseKey : HwBytes := slice c6In 4 33

@[expose] def chevalPubKey (s : HwBytes) : HwBytes :=
  if s = clamp cwSetup.spk then pkSpk else if s = clamp cwSetup.bobId then pkBob else toyPubKey

@[expose] def chevalInterp : ExternInterpretation := fun symbol arguments =>
  if symbol = x25519PublicKeySymbol then match arguments with | [s] => some (chevalPubKey s) | _ => none
  else if symbol = x25519AgreementSymbol then match arguments with | [_, point] => some (toyAgreement point) | _ => none
  else if symbol = aesCbcEncryptSymbol ∨ symbol = aesCbcDecryptSymbol then match arguments with | [text, _, _] => some text | _ => none
  else none

@[expose] def chevalRecords : ProtocolSetup := cwSetup.compRecords

private theorem length_slice_of_le {l : HwBytes} {off len : Nat} (h : off + len ≤ l.length) :
    (slice l off len).length = len := by simp only [slice, List.length_take, List.length_drop]; omega

private theorem blob0_length : blob0.length = 1813 := by rw [blob0_val]; decide +kernel
private theorem c1Out_length : c1Out.length = 1797 := by rw [c1Out_val]; decide +kernel
private theorem c3Out_length : c3Out.length = 1797 := by rw [c3Out_val]; decide +kernel
private theorem c6In_length : c6In.length = 1797 := by rw [c6In_val]; decide +kernel
private theorem s1_length : s1.length = 143 := length_slice_of_le (by have := c1Out_length; omega)
private theorem s3_length : s3.length = 143 := length_slice_of_le (by have := c3Out_length; omega)

private theorem coins0_length : coins0.length = 192 := by unfold coins0; rw [rngPieces0_raw]; decide +kernel
private theorem coins1_length : coins1.length = 64 := by rw [coins1_raw]; decide +kernel
private theorem coins2_length : coins2.length = 32 := by rw [coins2_raw]; decide +kernel
private theorem coins4_length : coins4.length = 192 := by unfold coins4; rw [rngPieces4_raw]; decide +kernel
private theorem coins5_length : coins5.length = 64 := by rw [coins5_raw]; decide +kernel
private theorem coins6_length : coins6.length = 32 := by rw [coins6_raw]; decide +kernel
private theorem pt1_length : pt1.length = 5 := by rw [pt1_raw]; decide +kernel
private theorem pt3_length : pt3.length = 6 := by rw [pt3_raw]; decide +kernel
private theorem pt5_length : pt5.length = 5 := by rw [pt5_raw]; decide +kernel

private theorem chevalPubKey_cases (P : HwBytes → Prop) (s : HwBytes)
    (h1 : P pkSpk) (h2 : P pkBob) (h3 : P toyPubKey) : P (chevalPubKey s) := by
  unfold chevalPubKey; split; · exact h1
  split; · exact h2
  exact h3

private theorem chevalPubKey_length (s : HwBytes) : (chevalPubKey s).length = 32 :=
  chevalPubKey_cases (fun x => x.length = 32) s
    (length_slice_of_le (by have := blob0_length; omega))
    (length_slice_of_le (by have := blob0_length; omega)) toyPubKey_length
private theorem chevalPubKey_lt_p25519 (s : HwBytes) : leValue ((chevalPubKey s).map BitVec.toNat) < p25519 :=
  chevalPubKey_cases (fun x => leValue (x.map BitVec.toNat) < p25519) s
    (by unfold pkSpk; rw [blob0_val]; decide +kernel)
    (by unfold pkBob; rw [blob0_val]; decide +kernel) toyPubKey_lt_p25519
private theorem chevalPubKey_not_lowOrder (s : HwBytes) : isLowOrderKey ((chevalPubKey s).map BitVec.toNat) = false :=
  chevalPubKey_cases (fun x => isLowOrderKey (x.map BitVec.toNat) = false) s
    (by unfold pkSpk; rw [blob0_val]; decide +kernel)
    (by unfold pkBob; rw [blob0_val]; decide +kernel) toyPubKey_not_lowOrder

private theorem chevalInterp_publicKey (s : HwBytes) :
    chevalInterp x25519PublicKeySymbol [s] = some (chevalPubKey s) := by simp [chevalInterp]
private theorem chevalInterp_agreement (s p : HwBytes) :
    chevalInterp x25519AgreementSymbol [s, p] = some (toyAgreement p) := by
  simp [chevalInterp, x25519PublicKeySymbol, x25519AgreementSymbol]
private theorem chevalInterp_torsion_none (args : List HwBytes) :
    chevalInterp x25519TorsionSymbol args = none := by
  have h1 : x25519TorsionSymbol ≠ x25519PublicKeySymbol := by decide
  have h2 : x25519TorsionSymbol ≠ x25519AgreementSymbol := by decide
  have h3 : x25519TorsionSymbol ≠ aesCbcEncryptSymbol := by decide
  have h4 : x25519TorsionSymbol ≠ aesCbcDecryptSymbol := by decide
  simp [chevalInterp, h1, h2, h3, h4]

private theorem chevalInterp_cryptoEquationsHold : ExternCryptoLawsHold chevalInterp where
  x25519_agreement_commutes a b := by
    simp only [chevalInterp_publicKey, Option.getD_some, chevalInterp_agreement,
      toyAgreement, chevalPubKey_not_lowOrder, Bool.false_eq_true, ↓reduceIte]
  x25519_agreement_length a p := by simp [chevalInterp_agreement, length_toyAgreement]
  x25519_public_key_length a := by simp [chevalInterp_publicKey, chevalPubKey_length]
  x25519_agreement_reads_u_coordinate a b b' hb hb' hu := by
    simp only [chevalInterp_agreement]
    have hl : isLowOrderKey (b.map BitVec.toNat) = isLowOrderKey (b'.map BitVec.toNat) := by
      simp only [isLowOrderKey, List.length_map, hb, hb']
      exact congrArg (fun u => (32 == 32 && lowOrderUs.contains u)) hu
    simp only [toyAgreement, hl]
  x25519_agreement_torsion_invariant secret point t := by
    simp only [chevalInterp_agreement]; congr 1; unfold torsionShift
    split <;> [rfl; simp [chevalInterp_torsion_none]]
  x25519_agreement_zero_iff_low_order a b _ _ := by
    rw [chevalInterp_agreement, Option.getD_some]; unfold toyAgreement
    cases isLowOrderKey (b.map BitVec.toNat)
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact toyNonzeroAgreement_ne_zero
    · simp only [↓reduceIte]
  x25519_public_key_not_low_order a _ := by simp [chevalInterp_publicKey, chevalPubKey_not_lowOrder]
  aes_cbc_decrypt_inverts_encrypt _ _ _ := by
    simp [chevalInterp, x25519PublicKeySymbol, x25519AgreementSymbol, aesCbcEncryptSymbol, aesCbcDecryptSymbol]
  aes_cbc_encrypt_of_decrypt _ _ _ _ _ _ h := by
    simp [chevalInterp, x25519PublicKeySymbol, x25519AgreementSymbol, aesCbcEncryptSymbol, aesCbcDecryptSymbol] at h ⊢
    exact h.symm
  hmac_tag_length _ _ _ h := by
    simp [chevalInterp, DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol, x25519PublicKeySymbol,
      x25519AgreementSymbol, aesCbcEncryptSymbol, aesCbcDecryptSymbol] at h

theorem chevalInterp_contractsHold : ExternContractsHoldCli chevalInterp :=
  ⟨chevalInterp_cryptoEquationsHold, fun s => by simp [chevalInterp_publicKey, chevalPubKey_lt_p25519],
   fun pk t _ _ hu hne _ => by
     have ht : torsionShift chevalInterp ((chevalInterp x25519PublicKeySymbol [pk]).getD []) t =
         (chevalInterp x25519PublicKeySymbol [pk]).getD [] := by
       unfold torsionShift; split <;> [rfl; simp [chevalInterp_torsion_none]]
     rw [ht] at hu; exact absurd hu hne⟩

private theorem chevalRecords_opaque : chevalRecords.opaqueBytes (setupPublic chevalRecords 5) = cwSetup.spkSig ∧
    chevalRecords.opaqueBytes (setupPublic chevalRecords 6) = cwSetup.kyberPk ∧
    chevalRecords.opaqueBytes (setupPublic chevalRecords 7) = cwSetup.kyberPkSig := by
  obtain ⟨h5, h6, h7⟩ := compRecords_public cwSetup
  refine ⟨?_, ?_, ?_⟩
  · rw [chevalRecords, h5]; dsimp only [PQXDHSpqrSetup.compRecords]
    rw [comp_gamma_sign, comp_gamma_randTerm_pos cwSetup 11 64 (by decide)]
    simp [PQXDHSpqrSetup.compSem, PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh]
  · rw [chevalRecords, h6]; dsimp only [PQXDHSpqrSetup.compRecords]; rw [comp_gamma_kemPk]; rfl
  · rw [chevalRecords, h7]; dsimp only [PQXDHSpqrSetup.compRecords]
    rw [comp_gamma_sign, comp_gamma_randTerm_pos cwSetup 17 64 (by decide)]
    simp [PQXDHSpqrSetup.compSem, PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, fillFresh_ne_11_17]

private theorem chevalRecords_randomsAt : DY.Libsignal.Composed.Refinement.setupRandomsAt cwSetup.compRecords =
    [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  simpa [show cwSetup.withOpk = false from rfl] using compRecords_randomsAt cwSetup

theorem chevalRecords_wf : ProtocolSetupWF chevalRecords := by
  obtain ⟨_, r, ⟨⟨_, _, _, hss, hk, hks, hsec, hslice⟩, _, _, _, _, _, _, _, _, ho5, ho6, ho7, hksB, _⟩, _⟩ :=
    Fixture.nonvacuous
  obtain ⟨ha, hb, hs, hnd⟩ : cwSetup.aliceId.length = 32 ∧ cwSetup.bobId.length = 32 ∧ cwSetup.spk.length = 32 ∧
      [cwSetup.aliceId, cwSetup.bobId, cwSetup.spk, fillFresh 11 64, fillFresh 16 64, fillFresh 17 64].Nodup := by
    decide +kernel
  obtain ⟨o5, o6, o7⟩ := chevalRecords_opaque
  refine ⟨compRecords_ne cwSetup, ?_, ?_,
    by dsimp only [ProtocolSetup.spkSigTerm] at hss ⊢; rw [o5, ← ho5]; exact hss,
    by dsimp only [ProtocolSetup.pqpkPubTerm] at hk ⊢; rw [o6, ← ho6]; exact hk,
    by dsimp only [ProtocolSetup.pqpkSigTerm] at hks ⊢; rw [o7, ← ho7]; exact hks,
    by show cwSetup.kyberSec.length = 3169; rw [← hksB]; exact hsec,
    by show slice cwSetup.kyberSec 1537 1568 = _
       dsimp only [ProtocolSetup.pqpkPubTerm] at hslice ⊢; rw [o6, ← hksB, ← ho6]; exact hslice⟩
  · rw [chevalRecords, chevalRecords_randomsAt]; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]
  · rw [chevalRecords, chevalRecords_randomsAt]; simpa [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh] using hnd

/-! ## Wire Parses, `CoinSplit`, and `CallsMatchSchedules` -/

@[expose] def cwBundle : PublicBundle where
  registrationId := cwSetup.regIdB; identityKey := ecKey pkBob; signedId := cwSetup.spkId
  signedKey := ecKey pkSpk; signedSig := cwSetup.spkSig; kyberId := cwSetup.kpkId
  kyberKey := kyberKey cwSetup.kyberPk; kyberSig := cwSetup.kyberPkSig; oneTime := none

private theorem bundleBlob_cwBundle : bundleBlob cwBundle = blob0 := by
  unfold cwBundle pkBob pkSpk; rw [blob0_val]; apply eq_of_beq; decide +kernel
private theorem parse_c1Out_msg : (parsePreKeyWire c1Out).map (·.message) = some s1 := by
  unfold s1; rw [c1Out_val]; apply eq_of_beq; decide +kernel
private theorem parse_c3Out_msg : (parsePreKeyWire c3Out).map (·.message) = some s3 := by
  unfold s3; rw [c3Out_val]; apply eq_of_beq; decide +kernel
private theorem parse_c5Out_msg : (parsePreKeyWire c5Out).map (·.message) = some s5 := by
  unfold s5; rw [c5Out_val]; apply eq_of_beq; decide +kernel
private theorem parse_c6In_fields : (parsePreKeyWire c6In).map (fun q => (q.message, q.baseKey.take 33)) =
    some (s3, c6BaseKey) := by unfold s3 c6BaseKey; rw [c6In_val, c3Out_val]; apply eq_of_beq; decide +kernel

private theorem sentBody_of_preKey {bs msg : HwBytes}
    (hh : bs.head? = some 3#8) (hp : (parsePreKeyWire bs).map (·.message) = some msg) :
    (sentBody bs).toList = [msg] := by
  cases hc : bs with
  | nil => simp [hc] at hh
  | cons b tl =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hh; subst hh
    simp only [sentBody, ← hc, show (3#8 : BitVec 8) ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag by decide,
      ↓reduceIte, hp, Option.toList]

private theorem canonicalPreKey_c1Out : CanonicalPreKey c1Out :=
  ⟨none, 7, 9, 1111, slice c1Out 40 32, slice c1Out 5 32, slice c1Out 229 1568, s1,
    length_slice_of_le (by have := c1Out_length; omega), length_slice_of_le (by have := c1Out_length; omega),
    length_slice_of_le (by have := c1Out_length; omega),
    by unfold s1; rw [c1Out_val]; apply eq_of_beq; decide +kernel⟩

private theorem canonicalPreKey_c6In : CanonicalPreKey c6In :=
  ⟨none, 7, 9, 1111, slice c6In 40 32, slice c6In 5 32, slice c6In 229 1568, s3,
    length_slice_of_le (by have := c6In_length; omega), length_slice_of_le (by have := c6In_length; omega),
    length_slice_of_le (by have := c6In_length; omega),
    by unfold s3; rw [c6In_val, c3Out_val]; apply eq_of_beq; decide +kernel⟩

@[expose] def chevalCliTrace : List MachineEvent :=
  [.recv blob0, .rng coins0, .pt pt1, .rng coins1, .send c1Out, .recv c1Out, .rng coins2, .accept pt1,
   .pt pt3, .rng coins3, .send c3Out, .recv blob0, .rng coins4,
   .pt pt5, .rng coins5, .send c5Out, .recv c6In, .rng coins6, .accept pt6Out]

@[expose] def chevalCalls : List (Participant × Bool) :=
  [("alice", true), ("alice", true), ("bob", true), ("alice", true),
   ("alice", true), ("alice", true), ("bob", true)]

section AssembledTrace
attribute [local irreducible] Symbolic.BugInjection.hexBytes
private theorem assembledHwTrace_eq : [.recv blob0] ++ rngPieces0.map .rng ++ [.pt pt1, .rng coins1, .send c1Out,
       .recv c1Out, .rng coins2, .accept pt1, .pt pt3, .send c3Out, .recv blob0] ++ rngPieces4.map .rng ++
      [.pt pt5, .rng coins5, .send c5Out, .recv c6In, .rng coins6, .accept pt6Out] = cwTrace := by
  rw [blob0_raw, rngPieces0_raw, pt1_raw, coins1_raw, c1Out_raw, coins2_raw, pt3_raw, c3Out_raw,
      rngPieces4_raw, pt5_raw, coins5_raw, c5Out_raw, c6In_raw, coins6_raw, pt6Out_raw]; rfl
end AssembledTrace

private theorem chevalCliTrace_coinSplit : CoinSplit chevalCliTrace cwTrace := by
  have ne_of : ∀ {ps : List HwBytes}, (ps.all (fun p => !p.isEmpty)) = true → ∀ p ∈ ps, p ≠ [] :=
    fun h p hp heq => by subst heq; have := List.all_eq_true.mp h [] hp; simp at this
  rw [← assembledHwTrace_eq]; simp only [chevalCliTrace, List.append_assoc, List.cons_append, List.nil_append]
  exact CoinSplit.keep (fun _ h => nomatch h) <|
    CoinSplit.split (pieces := rngPieces0) (by rw [rngPieces0_raw]; exact ne_of (by decide +kernel)) (List.prefix_refl _) <|
    CoinSplit.keep (fun _ h => nomatch h) <|
    CoinSplit.split (pieces := [coins1]) (by rw [coins1_raw]; exact ne_of (by decide +kernel)) (by simp) <|
    CoinSplit.keep (fun _ h => nomatch h) <| CoinSplit.keep (fun _ h => nomatch h) <|
    CoinSplit.split (pieces := [coins2]) (by rw [coins2_raw]; exact ne_of (by decide +kernel)) (by simp) <|
    CoinSplit.keep (fun _ h => nomatch h) <| CoinSplit.keep (fun _ h => nomatch h) <|
    CoinSplit.split (pieces := []) (fun _ h => nomatch h) List.nil_prefix <|
    CoinSplit.keep (fun _ h => nomatch h) <| CoinSplit.keep (fun _ h => nomatch h) <|
    CoinSplit.split (pieces := rngPieces4) (by rw [rngPieces4_raw]; exact ne_of (by decide +kernel)) (List.prefix_refl _) <|
    CoinSplit.keep (fun _ h => nomatch h) <|
    CoinSplit.split (pieces := [coins5]) (by rw [coins5_raw]; exact ne_of (by decide +kernel)) (by simp) <|
    CoinSplit.keep (fun _ h => nomatch h) <| CoinSplit.keep (fun _ h => nomatch h) <|
    CoinSplit.split (pieces := [coins6]) (by rw [coins6_raw]; exact ne_of (by decide +kernel)) (by simp) <|
    CoinSplit.keep (fun _ h => nomatch h) CoinSplit.nil

private theorem chevalCalls_fit : CallsMatchSchedules chevalCalls cwWho cwOk := by
  refine ⟨by decide, fun k p b hk hget => ?_⟩
  have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp [chevalCalls] at hk; omega
  rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [chevalCalls] at hget; obtain ⟨_, rfl⟩ := hget; rfl)

/-! ## Party Directories, Turns, Calls, and 7-Step `CliTracesMoves` Witness -/

@[expose] def aliceBaseList : List (String × HwBytes) := commonFiles chevalInterp chevalRecords "alice"
@[expose] def bobBaseList : List (String × HwBytes) :=
  commonFiles chevalInterp chevalRecords "bob" ++ bobPreKeyFiles chevalInterp chevalRecords
@[expose] def aliceSessPath : String := sessionPathOf chevalRecords "alice"
@[expose] def bobSessPath : String := sessionPathOf chevalRecords "bob"
@[expose] def aliceSessList : List (String × HwBytes) := aliceBaseList ++ [(aliceSessPath, chevalSessionBytes)]
@[expose] def bobSessList : List (String × HwBytes) := bobBaseList ++ [(bobSessPath, chevalSessionBytes)]
@[expose] def aliceInitDir : DirectorySnapshot := filesOf aliceBaseList
@[expose] def bobInitDir : DirectorySnapshot := filesOf bobBaseList
@[expose] def aliceSessDir : DirectorySnapshot := filesOf aliceSessList
@[expose] def bobSessDir : DirectorySnapshot := filesOf bobSessList

private theorem aliceSessPath_eq : aliceSessPath = CryptoVerification.SignalSession.sessionFile ⟨bobUuid, 1⟩ := rfl
private theorem bobSessPath_eq : bobSessPath = CryptoVerification.SignalSession.sessionFile ⟨aliceUuid, 1⟩ := by
  simp [bobSessPath, sessionPathOf, peerOf, peerNameOf, show chevalRecords.alice = "alice" from rfl,
    show ("bob" : String) ≠ "alice" by decide]

private theorem aliceBaseList_fp : ∀ x ∈ aliceBaseList, CliFilePath x.1 :=
  commonFiles_alice_cliFilePath chevalInterp chevalRecords
private theorem bobBaseList_fp : ∀ x ∈ bobBaseList, CliFilePath x.1 := fun x hx =>
  (List.mem_append.mp hx).elim (commonFiles_bob_cliFilePath chevalRecords_wf.1 x) (bobPreKeyFiles_cliFilePath rfl rfl rfl x)
private theorem aliceSessPath_fp : CliFilePath aliceSessPath := by rw [aliceSessPath_eq]; decide
private theorem bobSessPath_fp : CliFilePath bobSessPath := by rw [bobSessPath_eq]; decide
private theorem aliceSessList_fp : ∀ x ∈ aliceSessList, CliFilePath x.1 := fun x hx =>
  (List.mem_append.mp hx).elim (aliceBaseList_fp x) fun h => by rw [List.mem_singleton] at h; subst h; exact aliceSessPath_fp
private theorem bobSessList_fp : ∀ x ∈ bobSessList, CliFilePath x.1 := fun x hx =>
  (List.mem_append.mp hx).elim (bobBaseList_fp x) fun h => by rw [List.mem_singleton] at h; subst h; exact bobSessPath_fp

private theorem aliceBaseList_no_cb_sess :
    (∀ x ∈ aliceBaseList, normalizePath x.1 ≠ [coinsFile] ∧ (normalizePath x.1).head? ≠ some bundleDir) ∧
    (∀ x ∈ aliceBaseList, normalizePath x.1 ≠ normalizePath aliceSessPath) := by
  have hpeer : peerNameOf chevalRecords "alice" = bobUuid := rfl
  rw [aliceSessPath_eq]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    (simp only [aliceBaseList, commonFiles, hpeer, List.mem_cons, List.not_mem_nil, or_false] at hx
     rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide))

private theorem bobBaseList_no_cb_sess :
    (∀ x ∈ bobBaseList, normalizePath x.1 ≠ [coinsFile] ∧ (normalizePath x.1).head? ≠ some bundleDir) ∧
    (∀ x ∈ bobBaseList, normalizePath x.1 ≠ normalizePath bobSessPath) := by
  have hpeer : peerNameOf chevalRecords "bob" = aliceUuid := rfl
  rw [bobSessPath_eq]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    (rcases List.mem_append.mp hx with h1 | h2
     · simp only [commonFiles, hpeer, List.mem_cons, List.not_mem_nil, or_false] at h1
       rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
     · simp only [bobPreKeyFiles, show chevalRecords.withOpk = false from rfl, Bool.false_eq_true, ↓reduceIte,
         List.append_nil, show chevalRecords.spkId = 7 from rfl, show chevalRecords.kpkId = 9 from rfl,
         List.mem_cons, List.not_mem_nil, or_false] at h2
       rcases h2 with rfl | rfl | rfl <;> (dsimp only; decide))

private theorem scrub_sessDir {l : List (String × HwBytes)} (hl : ∀ x ∈ l, CliFilePath x.1)
    (hno : ∀ x ∈ l, normalizePath x.1 ≠ [coinsFile] ∧ (normalizePath x.1).head? ≠ some bundleDir) :
    scrub (filesOf l) = filesOf l := by
  simpa using scrub_filesOf_eq (base := l) (extra := []) hl (fun _ hm => nomatch hm) hno (fun _ hm => nomatch hm)

private theorem scrub_aliceSessDir : scrub aliceSessDir = aliceSessDir :=
  scrub_sessDir aliceSessList_fp fun x hx => (List.mem_append.mp hx).elim (aliceBaseList_no_cb_sess.1 x)
    fun h => by rw [List.mem_singleton] at h; subst h; rw [aliceSessPath_eq]; decide
private theorem scrub_bobSessDir : scrub bobSessDir = bobSessDir :=
  scrub_sessDir bobSessList_fp fun x hx => (List.mem_append.mp hx).elim (bobBaseList_no_cb_sess.1 x)
    fun h => by rw [List.mem_singleton] at h; subst h; rw [bobSessPath_eq]; decide

private theorem aliceBaseList_bounded : ∀ x ∈ aliceBaseList, x.2.length < 2 ^ 31 :=
  commonFiles_alice_bounded chevalInterp_cryptoEquationsHold chevalRecords_wf
private theorem bobBaseList_bounded : ∀ x ∈ bobBaseList, x.2.length < 2 ^ 31 := fun x hx =>
  (List.mem_append.mp hx).elim (commonFiles_bob_bounded chevalInterp_cryptoEquationsHold chevalRecords_wf x)
    (bobPreKeyFiles_bounded chevalInterp_cryptoEquationsHold chevalRecords_wf rfl x)
private theorem aliceSessList_bounded : ∀ x ∈ aliceSessList, x.2.length < 2 ^ 31 := fun x hx =>
  (List.mem_append.mp hx).elim (aliceBaseList_bounded x) fun h => by rw [List.mem_singleton.mp h]; exact chevalSessionBytes_lt
private theorem bobSessList_bounded : ∀ x ∈ bobSessList, x.2.length < 2 ^ 31 := fun x hx =>
  (List.mem_append.mp hx).elim (bobBaseList_bounded x) fun h => by rw [List.mem_singleton.mp h]; exact chevalSessionBytes_lt

@[expose] def mkTurn (aDir bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) : CliTurn where
  dirs := fun q => if q = "alice" then aDir else if q = "bob" then bDir else fun _ => none
  sent := sent; bobOff := bobOff

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot} {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) : CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_eq_mkTurn : CliTurn.init (initDirs chevalInterp chevalRecords) =
      mkTurn aliceInitDir bobInitDir [] false := by
  unfold CliTurn.init mkTurn; refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs, show chevalRecords.alice = "alice" from rfl, show chevalRecords.bob = "bob" from rfl,
    aliceInitDir, aliceBaseList, bobInitDir, bobBaseList]
  by_cases hpa : p = "alice"
  · subst hpa; simp
  · by_cases hpb : p = "bob"
    · subst hpb; simp [show ("bob" : String) ≠ "alice" by decide]
    · simp [hpa, hpb]

private theorem records_init_of_idle {l : List (String × HwBytes)} {sp : String}
    (hl : ∀ x ∈ l, CliFilePath x.1) (hno : ∀ x ∈ l, normalizePath x.1 ≠ normalizePath sp) :
    filesOf l sp = none := by
  rw [cliFilesOf_eq_evalAt hl]; split; · rfl
  split; · rfl
  exact cliEvalAt_idle hno none

private theorem records_alice_init (bDir sent off) :
    (mkTurn aliceInitDir bDir sent off).records chevalRecords "alice" = none := by
  simp [CliTurn.records, mkTurn, show sessionPathOf chevalRecords "alice" = aliceSessPath from rfl,
    aliceInitDir, records_init_of_idle aliceBaseList_fp aliceBaseList_no_cb_sess.2]

private theorem records_bob_init (aDir sent off) :
    (mkTurn aDir bobInitDir sent off).records chevalRecords "bob" = none := by
  simp [CliTurn.records, mkTurn, show ("bob" : String) ≠ "alice" by decide,
    show sessionPathOf chevalRecords "bob" = bobSessPath from rfl,
    bobInitDir, records_init_of_idle bobBaseList_fp bobBaseList_no_cb_sess.2]

private theorem records_alice_sess (bDir sent off) :
    (mkTurn aliceSessDir bDir sent off).records chevalRecords "alice" = some chevalSessionBytes := by
  have hsome := filesOf_last_session (recBytes := chevalSessionBytes) aliceBaseList_fp aliceSessPath_fp
    (by rw [aliceSessPath_eq]; decide)
  simp [CliTurn.records, mkTurn, show sessionPathOf chevalRecords "alice" = aliceSessPath from rfl,
    aliceSessDir, aliceSessList, hsome, chevalSessionBytes_ne_nil]

private theorem records_bob_sess (aDir sent off) :
    (mkTurn aDir bobSessDir sent off).records chevalRecords "bob" = some chevalSessionBytes := by
  have hsome := filesOf_last_session (recBytes := chevalSessionBytes) bobBaseList_fp bobSessPath_fp
    (by rw [bobSessPath_eq]; decide)
  simp [CliTurn.records, mkTurn, show ("bob" : String) ≠ "alice" by decide,
    show sessionPathOf chevalRecords "bob" = bobSessPath from rfl,
    bobSessDir, bobSessList, hsome, chevalSessionBytes_ne_nil]

private theorem clearSession_alice_mkTurn (bDir : DirectorySnapshot) (sent : List HwBytes) :
    (mkTurn aliceSessDir bDir sent false).clearSession chevalRecords "alice" =
      mkTurn aliceInitDir bDir sent false := by
  have hdir := clearSession_filesOf_eq (r := chevalRecords) (p := "alice")
    (base := aliceBaseList) (sPath := aliceSessPath) (recBytes := chevalSessionBytes)
    aliceBaseList_fp aliceSessPath_fp aliceBaseList_no_cb_sess.2
    (by rw [show sessionPathOf chevalRecords "alice" = aliceSessPath from rfl, aliceSessPath_eq]; decide)
    (fun q => if q = "bob" then bDir else fun _ => none) sent false
  unfold CliTurn.clearSession mkTurn; simp only [Bool.false_and]
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simpa [CliTurn.clearSession, aliceInitDir, aliceSessDir, aliceSessList] using hdir
  · simp [hqa]

open Classical in
private theorem after_alice_mkTurn {aDir bDir : DirectorySnapshot} {sent : List HwBytes}
    {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after chevalRecords c 0 out aliceSessDir = mkTurn aliceSessDir bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch chevalRecords (mkTurn aDir bDir sent false) c) :=
    fun ⟨_, hbob, _⟩ => absurd (hp.symm.trans hbob) (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch chevalRecords (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]; exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp, scrub_aliceSessDir]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

@[expose] def chevalRun : CliRun := fun i =>
  if i.argv = (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv then some (.exited 0 [] aliceSessDir)
  else if i.argv = (Cmd.send ⟨bobUuid, 1⟩).argv then
    if i.stdin = pt1 then some (.exited 0 c1Out aliceSessDir)
    else if i.stdin = pt3 then some (.exited 0 c3Out aliceSessDir)
    else if i.stdin = pt5 then some (.exited 0 c5Out aliceSessDir) else none
  else if i.argv = (Cmd.recv ⟨aliceUuid, 1⟩).argv then
    if i.stdin = c1Out then some (.exited 0 pt1 bobSessDir)
    else if i.stdin = c6In then some (.exited 0 pt6Out bobSessDir) else none
  else none

private theorem cwBundle_honestBundleDir : HonestBundleDir chevalInterp chevalRecords cwBundle := by
  have hsec : secretBytes chevalRecords 1 = cwSetup.bobId ∧ secretBytes chevalRecords 2 = cwSetup.spk := by
    constructor <;> (rw [chevalRecords, secretBytes, chevalRecords_randomsAt]; simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh])
  have hpub2 : pubBytes chevalInterp (secretBytes chevalRecords 2) = pkSpk := by
    rw [hsec.2, pubBytes, chevalInterp_publicKey, Option.getD_some, chevalPubKey,
      ite_eq_left (rfl : clamp cwSetup.spk = clamp cwSetup.spk)]
  have hpub1 : pubBytes chevalInterp (secretBytes chevalRecords 1) = pkBob := by
    rw [hsec.1, pubBytes, chevalInterp_publicKey, Option.getD_some, chevalPubKey,
      ite_eq_right (by decide +kernel : clamp cwSetup.bobId ≠ clamp cwSetup.spk),
      ite_eq_left (rfl : clamp cwSetup.bobId = clamp cwSetup.bobId)]
  have heq : honestPublicBundle chevalInterp chevalRecords = cwBundle := by
    unfold honestPublicBundle cwBundle
    rw [hpub1, hpub2, chevalRecords_opaque.1, chevalRecords_opaque.2.1, chevalRecords_opaque.2.2]; rfl
  rw [← heq]; exact honestBundleDir_honestPublicBundle chevalInterp_cryptoEquationsHold chevalRecords_wf

@[expose] def call0 : CliCall := ⟨"alice", .init ⟨bobUuid, 1⟩ bundleDir, cwBundle.files bundleDir, [], coins0⟩
@[expose] def call1 : CliCall := ⟨"alice", .send ⟨bobUuid, 1⟩, [], pt1, coins1⟩
@[expose] def call2 : CliCall := ⟨"bob", .recv ⟨aliceUuid, 1⟩, [], c1Out, coins2⟩
@[expose] def call3 : CliCall := ⟨"alice", .send ⟨bobUuid, 1⟩, [], pt3, coins3⟩
@[expose] def call4 : CliCall := ⟨"alice", .init ⟨bobUuid, 1⟩ bundleDir, cwBundle.files bundleDir, [], coins4⟩
@[expose] def call5 : CliCall := ⟨"alice", .send ⟨bobUuid, 1⟩, [], pt5, coins5⟩
@[expose] def call6 : CliCall := ⟨"bob", .recv ⟨aliceUuid, 1⟩, [], c6In, coins6⟩

@[expose] def mkInp (c : CliCall) (base : List (String × HwBytes)) : Inputs where
  argv := c.cmd.argv
  dirs := partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => [])
  files := base ++ c.extra; stdin := c.stdin

@[expose] def turn0 : CliTurn := mkTurn aliceInitDir bobInitDir [] false
@[expose] def turn1 : CliTurn := mkTurn aliceSessDir bobInitDir [] false
@[expose] def turn2 : CliTurn := mkTurn aliceSessDir bobInitDir [s1] false
@[expose] def turn3 : CliTurn := mkTurn aliceSessDir bobSessDir [s1] false
@[expose] def turn4Pre : CliTurn := mkTurn aliceSessDir bobSessDir [s1, s3] false
@[expose] def turn4 : CliTurn := mkTurn aliceInitDir bobSessDir [s1, s3] false
@[expose] def turn5 : CliTurn := mkTurn aliceSessDir bobSessDir [s1, s3] false
@[expose] def turn6 : CliTurn := mkTurn aliceSessDir bobSessDir [s1, s3, s5] false
@[expose] def turn7 : CliTurn := mkTurn aliceSessDir bobSessDir [s1, s3, s5] true

private theorem validCall_alice_init {bDir sent coins} (hc : coins.length = 192) :
    ValidCall chevalInterp chevalRecords (mkTurn aliceInitDir bDir sent false)
      ⟨"alice", .init ⟨bobUuid, 1⟩ bundleDir, cwBundle.files bundleDir, [], coins⟩ := by
  dsimp only [ValidCall, StdinBounded, BobCallAllowed]
  exact ⟨hc, trivial, by simpa [mkTurn, aliceInitDir] using filesBounded_of_cliFilePaths aliceBaseList_fp aliceBaseList_bounded,
    (fun h => nomatch h), rfl, rfl, rfl, rfl, records_alice_init _ _ _,
    honestBundleDir_to_flat_and_honest cwBundle_honestBundleDir⟩

private theorem validCall_alice_send {bDir sent pt coins} (hc : coins.length = 64)
    (hpt : pt.length < 2 ^ 32) (hsent : sent.length < 2 ^ 32 - 1) :
    ValidCall chevalInterp chevalRecords (mkTurn aliceSessDir bDir sent false)
      ⟨"alice", .send ⟨bobUuid, 1⟩, [], pt, coins⟩ := by
  dsimp only [ValidCall, StdinBounded, BobCallAllowed]
  refine ⟨hc, hpt, by simpa [mkTurn, aliceSessDir] using filesBounded_of_cliFilePaths aliceSessList_fp aliceSessList_bounded,
    (fun h => nomatch h), Or.inl rfl, rfl, rfl, hsent, ?_⟩
  rw [records_alice_sess]; simp

private theorem validCall_bob_recv {aDir bDir sent wire msg coins}
    (hb : FilesBounded bDir) (hc : coins.length = 32) (hwlen : wire.length = 1797)
    (hcan : CanonicalPreKey wire) (hmsgLen : msg.length = 143)
    (hparse : ∀ q, parsePreKeyWire wire = some q → q.message = msg) (hmem : msg ∈ sent) :
    ValidCall chevalInterp chevalRecords (mkTurn aDir bDir sent false)
      ⟨"bob", .recv ⟨aliceUuid, 1⟩, [], wire, coins⟩ := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  dsimp only [ValidCall, StdinBounded, BobCallAllowed]
  refine ⟨hc, ⟨fun body h => by rw [h] at hwlen; simp at hwlen; omega, fun _ => by omega,
      fun q hq => by rw [hparse q hq, hmsgLen]; omega,
      fun pkId sId kId rId ik ek ct m _ _ _ hst => by
        have := msg_length_le_preKeyWire pkId sId kId rId (ecKey ik) ek ct m; rw [← hst] at this; omega⟩,
    by simpa [mkTurn, hba] using hb, (fun h => nomatch h), Or.inr rfl, rfl, rfl,
    Or.inr ⟨rfl, Or.inl (canonicalPreKey_head_ne_whisper hcan),
      fun q hq => by rw [hparse q hq]; exact pqFromHonest_of_mem hmem⟩⟩

private theorem next_call0 : ValidCall chevalInterp chevalRecords turn0 call0 := validCall_alice_init coins0_length
private theorem next_call1 : ValidCall chevalInterp chevalRecords turn1 call1 :=
  validCall_alice_send coins1_length (by rw [pt1_length]; omega) (by decide)
private theorem next_call2 : ValidCall chevalInterp chevalRecords turn2 call2 :=
  validCall_bob_recv (filesBounded_of_cliFilePaths bobBaseList_fp bobBaseList_bounded) coins2_length c1Out_length
    canonicalPreKey_c1Out s1_length (fun q hq => by have := parse_c1Out_msg; rw [hq] at this; exact Option.some.inj this) (by simp)
private theorem next_call3 : ValidCall chevalInterp chevalRecords turn3 call3 :=
  validCall_alice_send List.length_replicate (by rw [pt3_length]; omega) (by decide)
private theorem next_call4 : ValidCall chevalInterp chevalRecords turn4 call4 := validCall_alice_init coins4_length
private theorem next_call5 : ValidCall chevalInterp chevalRecords turn5 call5 :=
  validCall_alice_send coins5_length (by rw [pt5_length]; omega) (by decide)
private theorem next_call6 : ValidCall chevalInterp chevalRecords turn6 call6 :=
  validCall_bob_recv (filesBounded_of_cliFilePaths bobSessList_fp bobSessList_bounded) coins6_length c6In_length
    canonicalPreKey_c6In s3_length
    (fun q hq => by have := parse_c6In_fields; rw [hq] at this; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this; exact this.1)
    (by simp)

private theorem c6BaseKey_take2 : c6BaseKey.take 2 = [0x05#8, 0x50#8] := by
  unfold c6BaseKey; rw [c6In_val]; decide +kernel

theorem preKeyNoMatch_call6 : PreKeyNoMatch chevalRecords turn6 call6 := by
  have hnot : ¬ EligibleForSessionPromotion chevalSessionBytes c6In := by
    rintro ⟨rr, p, hrec, hprev, hp, hbk⟩
    have hf := parse_c6In_fields; rw [hp] at hf
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
    have hbk_eq : rr.current.aliceBaseKey = c6BaseKey := hbk.trans hf.2
    have h1 := chevalSessionBytes_recordBytes_aliceBaseKey_take2 hrec hprev
    rw [hbk_eq, c6BaseKey_take2] at h1; cases h1
  dsimp only [PreKeyNoMatch, call6]
  refine ⟨rfl, ⟨_, rfl⟩, canonicalPreKey_head_ne_whisper canonicalPreKey_c6In, chevalSessionBytes, ?_, hnot⟩
  rw [turn6, show chevalRecords.bob = "bob" from rfl]
  exact records_bob_sess aliceSessDir [s1, s3, s5] false

open Classical in
private theorem after_bob_mkTurn {aDir bDir : DirectorySnapshot} {sent : List HwBytes}
    {c : CliCall} {out : HwBytes} {b : Bool} (hp : c.party = "bob") (hcmd : c.cmd = .recv ⟨aliceUuid, 1⟩)
    (hdec : decide (0 = 0 ∧ PreKeyNoMatch chevalRecords (mkTurn aDir bDir sent false) c) = b) :
    (mkTurn aDir bDir sent false).after chevalRecords c 0 out bobSessDir = mkTurn aDir bobSessDir sent b := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch chevalRecords (mkTurn aDir bDir sent false) c)) = b := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or, hdec]
  unfold CliTurn.after; rw [hbob]; simp only [hp, hcmd, scrub_bobSessDir, List.append_nil]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) rfl rfl
  by_cases hqa : q = "alice"
  · subst hqa; simp [hba.symm]
  · by_cases hqb : q = "bob" <;> simp [hqa, hqb]

open Classical in
private theorem after_call6 : turn6.after chevalRecords call6 0 pt6Out bobSessDir = turn7 :=
  after_bob_mkTurn rfl rfl (decide_eq_true ⟨rfl, preKeyNoMatch_call6⟩)

private theorem sentBody_c1Out : (sentBody c1Out).toList = [s1] :=
  sentBody_of_preKey (by rw [c1Out_val]; decide +kernel) parse_c1Out_msg
private theorem sentBody_c3Out : (sentBody c3Out).toList = [s3] :=
  sentBody_of_preKey (by rw [c3Out_val]; decide +kernel) parse_c3Out_msg
private theorem sentBody_c5Out : (sentBody c5Out).toList = [s5] :=
  sentBody_of_preKey (by rw [c5Out_val]; decide +kernel) parse_c5Out_msg
private theorem pt5_ne_pt1 : pt5 ≠ pt1 := by rw [pt5_raw, pt1_raw]; decide +kernel
private theorem c6In_ne_c1Out : c6In ≠ c1Out := fun h => by
  have h8 := congrArg (List.take 8) h; rw [c6In_val, c1Out_val] at h8; exact absurd h8 (by decide +kernel)

private theorem cliEntryEvents_init (p : Participant) (peer : CryptoVerification.SignalSession.Address)
    (dir : String) (b : List (String × HwBytes)) (s cs : HwBytes)
    (pb : CryptoVerification.SignalSession.PublicBundle) (h : parseBundleFiles (filesOf b) = some pb) :
    cliEntryEvents ⟨p, .init peer dir, b, s, cs⟩ = [.recv (bundleBlob pb), .rng cs] := by
  simp [cliEntryEvents, h]

private theorem chevalCliTrace_eq : ([] : List MachineEvent) ++ cliEntryEvents call0 ++ cliExitEvents call0 0 [] ++
    (([] : List MachineEvent) ++ cliEntryEvents call1 ++ cliExitEvents call1 0 c1Out ++
    (([] : List MachineEvent) ++ cliEntryEvents call2 ++ cliExitEvents call2 0 pt1 ++
    (([] : List MachineEvent) ++ cliEntryEvents call3 ++ cliExitEvents call3 0 c3Out ++
    (([] : List MachineEvent) ++ cliEntryEvents call4 ++ cliExitEvents call4 0 [] ++
    (([] : List MachineEvent) ++ cliEntryEvents call5 ++ cliExitEvents call5 0 c5Out ++
    (([] : List MachineEvent) ++ cliEntryEvents call6 ++ cliExitEvents call6 0 pt6Out ++ [])))))) = chevalCliTrace := by
  have hparse := parseBundleFiles_of_honestBundleDir cwBundle_honestBundleDir
  have he0 : cliEntryEvents call0 = [.recv blob0, .rng coins0] := by
    rw [call0, cliEntryEvents_init _ _ _ _ _ _ _ hparse, bundleBlob_cwBundle]
  have he4 : cliEntryEvents call4 = [.recv blob0, .rng coins4] := by
    rw [call4, cliEntryEvents_init _ _ _ _ _ _ _ hparse, bundleBlob_cwBundle]
  rw [he0, he4]
  simp only [cliEntryEvents, cliExitEvents, call0, call1, call2, call3, call4, call5, call6,
    chevalCliTrace, List.nil_append, List.cons_append, List.append_nil]

private theorem chevalStep {t t' : CliTurn} {c : CliCall} {base : List (String × HwBytes)}
    {out : HwBytes} {files : DirectorySnapshot} {τ calls}
    (hdir : t.dirs c.party = filesOf base) (hbfp : ∀ x ∈ base, CliFilePath x.1)
    (hbunfp : ∀ x ∈ c.bundle, CliFilePath x.1) (hblen : ∀ x ∈ base, x.2.length < 2 ^ 31)
    (hbunlen : ∀ x ∈ c.bundle, x.2.length < 2 ^ 31) (hclen : coinsLen c.cmd < 2 ^ 31)
    (hnc : ValidCall chevalInterp chevalRecords t c)
    (hrun : runFnToRelation chevalRun (mkInp c base) (some (.exited 0 out files)))
    (haft : t.after chevalRecords c 0 out files = t')
    (hrest : CliTracesMoves (runFnToRelation chevalRun) chevalInterp chevalRecords t' τ calls) :
    CliTracesMoves (runFnToRelation chevalRun) chevalInterp chevalRecords t
      (([] : List MachineEvent) ++ cliEntryEvents c ++ cliExitEvents c 0 out ++ τ) ((c.party, true) :: calls) :=
  CliTracesMoves.step (leaks := []) (i := mkInp c base) (fun _ h => nomatch h) hnc
    (hdir ▸ inputsFor_of_cliFilePaths c base hbfp hbunfp hblen hbunlen (hnc.1 ▸ hclen))
    hrun (haft.symm ▸ hrest)

theorem chevalCliTraces_admitted : CliTracesMoves (runFnToRelation chevalRun) chevalInterp chevalRecords
      (CliTurn.init (initDirs chevalInterp chevalRecords)) chevalCliTrace chevalCalls := by
  rw [initTurn_eq_mkTurn, ← chevalCliTrace_eq]
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haS : (Cmd.send ⟨bobUuid, 1⟩).argv ≠ (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv := by decide
  have haR1 : (Cmd.recv ⟨aliceUuid, 1⟩).argv ≠ (Cmd.init ⟨bobUuid, 1⟩ bundleDir).argv := by decide
  have haR2 : (Cmd.recv ⟨aliceUuid, 1⟩).argv ≠ (Cmd.send ⟨bobUuid, 1⟩).argv := by decide
  have hpt31 : pt3 ≠ pt1 := fun h => by have := congrArg List.length h; rw [pt3_length, pt1_length] at this; cases this
  have hpt53 : pt5 ≠ pt3 := fun h => by have := congrArg List.length h; rw [pt5_length, pt3_length] at this; cases this
  have hcwB_len : ∀ x ∈ cwBundle.files bundleDir, x.2.length < 2 ^ 31 :=
    fun x hx => ((honestBundleDir_to_flat_and_honest cwBundle_honestBundleDir).1 x hx).2
  have mkAliceInit : ∀ {bDir sent c t' τ calls}, c.party = "alice" → c.cmd = .init ⟨bobUuid, 1⟩ bundleDir →
      c.bundle = cwBundle.files bundleDir → ValidCall chevalInterp chevalRecords (mkTurn aliceInitDir bDir sent false) c →
      t' = mkTurn aliceSessDir bDir sent false →
      CliTracesMoves (runFnToRelation chevalRun) chevalInterp chevalRecords t' τ calls →
      CliTracesMoves (runFnToRelation chevalRun) chevalInterp chevalRecords (mkTurn aliceInitDir bDir sent false)
        (([] : List MachineEvent) ++ cliEntryEvents c ++ cliExitEvents c 0 [] ++ τ) ((c.party, true) :: calls) :=
    fun {bDir sent c t' _ _} hp hcmd hbun hnc ht' hrest =>
      chevalStep (t' := t') (files := aliceSessDir) (by simp [mkTurn, hp, aliceInitDir]) aliceBaseList_fp
        (hbun ▸ bundleFiles_cliFilePath cwBundle) aliceBaseList_bounded (hbun ▸ hcwB_len)
        (by rw [hcmd]; decide) hnc
        (by simp [runFnToRelation, chevalRun, mkInp, hcmd])
        (by simpa [hcmd, ht'] using after_alice_mkTurn (aDir := aliceInitDir) (bDir := bDir) (sent := sent) (c := c) (out := []) hp) hrest
  have mkAliceSend : ∀ {bDir sent c out body t' τ calls}, c.party = "alice" → c.cmd = .send ⟨bobUuid, 1⟩ →
      c.bundle = [] → (sentBody out).toList = [body] →
      ValidCall chevalInterp chevalRecords (mkTurn aliceSessDir bDir sent false) c →
      runFnToRelation chevalRun (mkInp c aliceSessList) (some (.exited 0 out aliceSessDir)) →
      t' = mkTurn aliceSessDir bDir (sent ++ [body]) false →
      CliTracesMoves (runFnToRelation chevalRun) chevalInterp chevalRecords t' τ calls →
      CliTracesMoves (runFnToRelation chevalRun) chevalInterp chevalRecords (mkTurn aliceSessDir bDir sent false)
        (([] : List MachineEvent) ++ cliEntryEvents c ++ cliExitEvents c 0 out ++ τ) ((c.party, true) :: calls) :=
    fun {bDir sent c out _ t' _ _} hp hcmd hbun hsb hnc hrun ht' hrest =>
      chevalStep (t' := t') (by simp [mkTurn, hp, aliceSessDir]) aliceSessList_fp
        (hbun ▸ fun _ h => nomatch h) aliceSessList_bounded (hbun ▸ fun _ h => nomatch h)
        (by rw [hcmd]; decide) hnc hrun
        (by simpa [hcmd, hsb, ht'] using after_alice_mkTurn (aDir := aliceSessDir) (bDir := bDir) (sent := sent) (c := c) (out := out) hp) hrest
  refine mkAliceInit (c := call0) (t' := turn1) rfl rfl rfl next_call0 rfl ?_
  refine mkAliceSend (c := call1) (t' := turn2) rfl rfl rfl sentBody_c1Out next_call1
    (by simp [runFnToRelation, chevalRun, mkInp, call1, haS]) rfl ?_
  refine chevalStep (t' := turn3) (by simp [turn2, mkTurn, call2, hba, bobInitDir]) bobBaseList_fp
    (fun _ h => nomatch h) bobBaseList_bounded (fun _ h => nomatch h) (by decide) next_call2
    (by simp [runFnToRelation, chevalRun, mkInp, call2, haR1, haR2])
    (after_bob_mkTurn rfl rfl (decide_eq_false fun ⟨_, _, _, _, _, hrec, _⟩ => by
      rw [show chevalRecords.bob = "bob" from rfl, records_bob_init] at hrec; cases hrec)) ?_
  refine mkAliceSend (c := call3) (t' := turn4Pre) rfl rfl rfl sentBody_c3Out next_call3
    (by simp [runFnToRelation, chevalRun, mkInp, call3, haS, hpt31]) rfl ?_
  refine CliTracesMoves.clear "alice" ((clearSession_alice_mkTurn bobSessDir [s1, s3]).symm ▸ ?_)
  refine mkAliceInit (c := call4) (t' := turn5) rfl rfl rfl next_call4 rfl ?_
  refine mkAliceSend (c := call5) (t' := turn6) rfl rfl rfl sentBody_c5Out next_call5
    (by simp [runFnToRelation, chevalRun, mkInp, call5, haS, pt5_ne_pt1, hpt53]) rfl ?_
  exact chevalStep (t' := turn7) (by simp [turn6, mkTurn, call6, hba, bobSessDir]) bobSessList_fp
    (fun _ h => nomatch h) bobSessList_bounded (fun _ h => nomatch h) (by decide) next_call6
    (by simp [runFnToRelation, chevalRun, mkInp, call6, haR1, haR2, c6In_ne_c1Out])
    after_call6 (CliTracesMoves.done turn7)

/-! ## Main Non-Vacuity Theorems -/

/-- Non-vacuity witness showing that the CLI guards (`initDirs`, `ValidCall`, `CliTracesMoves`,
`CoinSplit`, `CallsMatchSchedules`) admit the 7-call `cheval26-weak-state` trace. -/
theorem cheval26_weak_state_admitted : ExternContractsHoldCli chevalInterp ∧ ProtocolSetupWF chevalRecords ∧
    ∃ (run : CliRun) (τ_cli : List MachineEvent) (calls : List (DY.Participant × Bool)), calls.length = 7 ∧
      CliTracesMoves (runFnToRelation run) chevalInterp chevalRecords
        (CliTurn.init (initDirs chevalInterp chevalRecords)) τ_cli calls ∧
      CoinSplit τ_cli Symbolic.Proofs.Tests.Refinement.Cli.Cheval26.Fixture.trace ∧
      CallsMatchSchedules calls Symbolic.Proofs.Tests.Refinement.Cli.Cheval26.Fixture.who
        Symbolic.Proofs.Tests.Refinement.Cli.Cheval26.Fixture.ok :=
  ⟨chevalInterp_contractsHold, chevalRecords_wf, chevalRun, chevalCliTrace, chevalCalls,
    rfl, chevalCliTraces_admitted, chevalCliTrace_coinSplit, chevalCalls_fit⟩

/-- Companion witness showing that the 7th call (`call6`, Bob's pre-key `recv`) is admitted at
`turn6`, satisfies `PreKeyNoMatch` (`¬ EligibleForSessionPromotion`), and sets `bobOff = true`. -/
theorem cheval26_weak_state_last_call_preKeyNoMatch : ValidCall chevalInterp chevalRecords turn6 call6 ∧
    PreKeyNoMatch chevalRecords turn6 call6 ∧
    (turn6.after chevalRecords call6 0 pt6Out bobSessDir).bobOff = true :=
  ⟨next_call6, preKeyNoMatch_call6, by rw [after_call6]; rfl⟩

#print axioms cheval26_weak_state_admitted
#print axioms cheval26_weak_state_last_call_preKeyNoMatch

end Symbolic.Proofs.Tests.Refinement.Cli.Cheval26
