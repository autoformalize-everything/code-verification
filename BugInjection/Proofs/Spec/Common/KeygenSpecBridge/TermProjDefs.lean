/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Definitions and Unfolding Equations for `KeygenSpecBridge.TermProj`

Defines the term-level projection `projTerm` from `keygen` traces (`setupTraceN ks`, `nA = 0`,
`nB ∈ {0, 1}`) to legacy traces (`setupTrace r0` + `padNetSteps`), its left inverse `unprojTerm`,
the projected ghost `projGhost`, and the structural safety invariants (`SafeTerm`, `FillKnows`,
`EncapEntropyKnown`) together with their exact `DY.Bytes.rec` unfolding equations.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics gamma litOf pubBytes randTerm)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOtKyberNonce
   keygenOtKyberSeed keygenSpkNonce keygenSpkSec realKemDecap realKemPk realOpaqueSem
   realXeddsaSignSym)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem patchInterpForKeygen realKemPk_length)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (ComposedHomSpec ComposedPredSpec composedHom composedPred composedRec_concat
   composedRec_dhPk composedRec_dh_pack composedRec_kdf composedRec_kemEncap composedRec_kemPk
   composedRec_kemRej composedRec_kemSS composedRec_lit composedRec_rand composedRec_sign
   composedRec_spqrChainKey composedRec_spqrInit composedRec_spqrRecvKey composedRec_spqrRecvSt
   composedRec_spqrSendKey composedRec_spqrSendMsg composedRec_spqrSendSt composedRec_sym
   composedRec_trWire composedRec_trunc composedRec_var composedRec_vk tagTerm termDepth
   zeroPad zeroTree)

/-! ## 1. Primitive Length Lemmas (`realXeddsaSignSym`, `realKemDecap`) -/

theorem realXeddsaSignSym_length (sk nonce msg : HwBytes) :
    (realXeddsaSignSym sk nonce msg).length = 64 := by
  simp only [realXeddsaSignSym, CryptoGames.XEdDSA.realXeddsaSign,
    CryptoGames.XEdDSA.realXeddsaPrims, CryptoGames.XEdDSA.realXeddsaPrimsBase,
    CryptoGames.XEdDSA.realScalarAdd, VerifiedLibraries.Common.encodeEd,
    VerifiedLibraries.Common.natToLeBytes, List.length_map, List.length_append,
    List.length_take, List.length_range, List.length_singleton]
  decide

theorem realKemDecap_length (seed ct : HwBytes) (hct : ct.length = 1568) :
    (realKemDecap seed ct).length = 32 := by
  simp only [realKemDecap, hct, ↓reduceIte]
  exact List.Vector.toList_length _

/-! ## 2. Projection Configuration `ProjCfg` -/

/-- Bundles the parameters of the `keygen → legacy` term projection. -/
structure ProjCfg where
  interp : ExternInterpretation
  ks : KeygenSetup
  w : PQXDHSpqrSetup
  gN : Ghost
  M : Nat

namespace ProjCfg

@[expose] def baseA (cfg : ProjCfg) : Nat :=
  if cfg.w.withOpk then 32 else 22

@[expose] noncomputable def interp' (cfg : ProjCfg) : ExternInterpretation :=
  patchInterpForKeygen cfg.interp cfg.w (keygenLrKyberSeed cfg.ks.coinsB)

@[expose] noncomputable def S0 (cfg : ProjCfg) : OpaqueSymbolSemantics :=
  bridgeSem cfg.interp cfg.ks

@[expose] noncomputable def SN (cfg : ProjCfg) : OpaqueSymbolSemantics :=
  realOpaqueSem cfg.interp

@[expose] def extraPubSpkA (cfg : ProjCfg) : DY.Bytes :=
  DY.DiffieHellman.dhPk (randTerm cfg.baseA 32)

@[expose] def extraSigSpkA (cfg : ProjCfg) : DY.Bytes :=
  DY.Signature.sign (randTerm 0 32) (randTerm (cfg.baseA + 1) 64)
    (DY.Libsignal.PQXDH.encodeEC cfg.extraPubSpkA)

@[expose] def extraPubPqA (cfg : ProjCfg) : DY.Bytes :=
  DY.PQKem.kemPk (randTerm (cfg.baseA + 6) 64)

@[expose] def extraSigPqA (cfg : ProjCfg) : DY.Bytes :=
  DY.Signature.sign (randTerm 0 32) (randTerm (cfg.baseA + 7) 64)
    (DY.Libsignal.PQXDH.encodeKEM cfg.extraPubPqA)

@[expose] def extraPubOtB : DY.Bytes :=
  DY.PQKem.kemPk (randTerm 26 64)

@[expose] def extraSigOtB : DY.Bytes :=
  DY.Signature.sign (randTerm 5 32) (randTerm 27 64)
    (DY.Libsignal.PQXDH.encodeKEM extraPubOtB)

@[expose] def vSpkA (cfg : ProjCfg) : HwBytes :=
  pubBytes cfg.interp (keygenSpkSec cfg.ks.coinsA)

@[expose] def vSigSpkA (cfg : ProjCfg) : HwBytes :=
  realXeddsaSignSym (keygenIkSec cfg.ks.coinsA) (keygenSpkNonce cfg.ks.coinsA)
    (DY.Libsignal.Composed.Refinement.ecKey cfg.vSpkA)

@[expose] noncomputable def vPqA (cfg : ProjCfg) : HwBytes :=
  realKemPk (keygenLrKyberSeed cfg.ks.coinsA)

@[expose] noncomputable def vSigPqA (cfg : ProjCfg) : HwBytes :=
  realXeddsaSignSym (keygenIkSec cfg.ks.coinsA) (keygenLrKyberNonce cfg.ks.coinsA)
    (DY.Libsignal.Composed.Refinement.kyberKey cfg.vPqA)

@[expose] noncomputable def vOtB (cfg : ProjCfg) : HwBytes :=
  realKemPk (keygenOtKyberSeed cfg.ks.coinsB 0)

@[expose] noncomputable def vSigOtB (cfg : ProjCfg) : HwBytes :=
  realXeddsaSignSym (keygenIkSec cfg.ks.coinsB) (keygenOtKyberNonce cfg.ks.coinsB 0)
    (DY.Libsignal.Composed.Refinement.kyberKey cfg.vOtB)

@[expose] def setupPayload (k : Nat) : DY.Bytes :=
  DY.Concat.concat (litOf []) (zeroPad k)

@[expose] def fillPayload (t : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad 1) (zeroTree t)

@[expose] def tSpkA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 0) cfg.vSpkA

@[expose] def tSigSpkA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 1) cfg.vSigSpkA

@[expose] noncomputable def tPqA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 2) cfg.vPqA

@[expose] noncomputable def tSigPqA (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 3) cfg.vSigPqA

@[expose] noncomputable def tOtB (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 4) cfg.vOtB

@[expose] noncomputable def tSigOtB (cfg : ProjCfg) : DY.Bytes :=
  tagTerm cfg.M (setupPayload 5) cfg.vSigOtB

@[expose] def bobSpkSigTerm : DY.Bytes :=
  DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
    (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))

@[expose] def bobLrPqSigTerm : DY.Bytes :=
  DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
    (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))

end ProjCfg

/-! ## 3. Structural Safety Invariant `SafeTerm` -/

open ProjCfg

private def safeTermSpec (cfg : ProjCfg) : ComposedPredSpec where
  onRand x _ :=
    x.pack ≠ randTerm 11 64 ∧
    x.pack ≠ randTerm 16 64 ∧
    x.pack ≠ randTerm 17 64 ∧
    x.pack ≠ randTerm cfg.baseA 32 ∧
    x.pack ≠ randTerm (cfg.baseA + 1) 64 ∧
    x.pack ≠ randTerm (cfg.baseA + 6) 64 ∧
    x.pack ≠ randTerm (cfg.baseA + 7) 64 ∧
    (cfg.w.withOpk = true → x.pack ≠ randTerm 26 64 ∧ x.pack ≠ randTerm 27 64)
  onDhPk x rec := x.sk = randTerm cfg.baseA 32 ∨ rec x.sk
  onDh x rec :=
    (∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) ∧
    ((x.sk = randTerm cfg.baseA 32 ∧
        ∃ s, x.pk = DY.DiffieHellman.dhPk s ∧ rec x.pk ∧ s ≠ randTerm cfg.baseA 32) ∨
     (rec x.pk ∧ rec x.sk))
  onKemPk x rec :=
    x.sk = randTerm 16 64 ∨
    x.sk = randTerm (cfg.baseA + 6) 64 ∨
    (cfg.w.withOpk = true ∧ x.sk = randTerm 26 64) ∨
    rec x.sk
  onKemRej x rec := (x.sk = randTerm 16 64 ∨ rec x.sk) ∧ rec x.cipher
  onSign x rec :=
    x.pack = cfg.extraSigSpkA ∨
    x.pack = cfg.extraSigPqA ∨
    (cfg.w.withOpk = true ∧ x.pack = extraSigOtB) ∨
    x.pack = bobSpkSigTerm ∨
    x.pack = bobLrPqSigTerm ∨
    (x.sk ≠ randTerm 5 32 ∧ rec x.sk ∧ rec x.nonce ∧ rec x.msg)

/-- Trace-independent structural safety invariant on `keygen` terms: normalized `Dh`, Bob's
`randTerm 11/16/17` and extra setup randoms only in their canonical setup/protocol positions,
and `RejKey` only with `randTerm 16 64`. -/
def SafeTerm (cfg : ProjCfg) (t : DY.Bytes) : Prop :=
  composedPred (safeTermSpec cfg) t

local macro "def_st2 " n:ident "(" ty:term ")" a:ident b:ident cr:ident : command => `(
  theorem $n (cfg : ProjCfg) (x : $ty) :
      SafeTerm cfg x.pack ↔ SafeTerm cfg x.$a ∧ SafeTerm cfg x.$b :=
    iff_of_eq ($cr (safeTermSpec cfg).toComposedRecSpec x))

local macro "def_st3 " n:ident "(" ty:term ")" a:ident b:ident c:ident cr:ident : command => `(
  theorem $n (cfg : ProjCfg) (x : $ty) :
      SafeTerm cfg x.pack ↔ SafeTerm cfg x.$a ∧ SafeTerm cfg x.$b ∧ SafeTerm cfg x.$c :=
    iff_of_eq ($cr (safeTermSpec cfg).toComposedRecSpec x))

theorem safeTerm_rand (cfg : ProjCfg) (x : DY.Random.Random DY.Bytes) :
    SafeTerm cfg x.pack ↔
      x.pack ≠ randTerm 11 64 ∧ x.pack ≠ randTerm 16 64 ∧ x.pack ≠ randTerm 17 64 ∧
      x.pack ≠ randTerm cfg.baseA 32 ∧ x.pack ≠ randTerm (cfg.baseA + 1) 64 ∧
      x.pack ≠ randTerm (cfg.baseA + 6) 64 ∧ x.pack ≠ randTerm (cfg.baseA + 7) 64 ∧
      (cfg.w.withOpk = true → x.pack ≠ randTerm 26 64 ∧ x.pack ≠ randTerm 27 64) :=
  iff_of_eq (composedRec_rand (safeTermSpec cfg).toComposedRecSpec x)
theorem safeTerm_lit (cfg : ProjCfg) (x : DY.Literal.Literal.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ True :=
  iff_of_eq (composedRec_lit (safeTermSpec cfg).toComposedRecSpec x)
theorem safeTerm_concat (cfg : ProjCfg) (l r : DY.Bytes) :
    SafeTerm cfg (DY.Concat.concat l r) ↔ SafeTerm cfg l ∧ SafeTerm cfg r :=
  iff_of_eq (composedRec_concat (safeTermSpec cfg).toComposedRecSpec l r)
theorem safeTerm_dhPk (cfg : ProjCfg) (s : DY.Bytes) :
    SafeTerm cfg (DY.DiffieHellman.dhPk s) ↔ s = randTerm cfg.baseA 32 ∨ SafeTerm cfg s :=
  iff_of_eq (composedRec_dhPk (safeTermSpec cfg).toComposedRecSpec s)
theorem safeTerm_dh_pack (cfg : ProjCfg) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔
      (∀ s, x.pk = DY.DiffieHellman.dhPk s → x.sk ≤ s) ∧
      ((x.sk = randTerm cfg.baseA 32 ∧
          ∃ s, x.pk = DY.DiffieHellman.dhPk s ∧ SafeTerm cfg x.pk ∧ s ≠ randTerm cfg.baseA 32) ∨
       (SafeTerm cfg x.pk ∧ SafeTerm cfg x.sk)) :=
  iff_of_eq (composedRec_dh_pack (safeTermSpec cfg).toComposedRecSpec x)
theorem safeTerm_kdf (cfg : ProjCfg) (s i : DY.Bytes) :
    SafeTerm cfg (DY.KdfExtract.kdfExtract s i) ↔ SafeTerm cfg s ∧ SafeTerm cfg i :=
  iff_of_eq (composedRec_kdf (safeTermSpec cfg).toComposedRecSpec s i)
theorem safeTerm_sym (cfg : ProjCfg) (k i m : DY.Bytes) :
    SafeTerm cfg (DY.SymEnc.symEnc k i m) ↔ SafeTerm cfg k ∧ SafeTerm cfg i ∧ SafeTerm cfg m :=
  iff_of_eq (composedRec_sym (safeTermSpec cfg).toComposedRecSpec k i m)
theorem safeTerm_trunc (cfg : ProjCfg) (a : DY.Bytes) :
    SafeTerm cfg (DY.Trunc.trunc8 a) ↔ SafeTerm cfg a :=
  iff_of_eq (composedRec_trunc (safeTermSpec cfg).toComposedRecSpec a)
theorem safeTerm_var (cfg : ProjCfg) (x : DY.X25519.Variant.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ SafeTerm cfg x.key :=
  iff_of_eq (composedRec_var (safeTermSpec cfg).toComposedRecSpec x)
theorem safeTerm_kemPk (cfg : ProjCfg) (s : DY.Bytes) :
    SafeTerm cfg (DY.PQKem.kemPk s) ↔
      s = randTerm 16 64 ∨ s = randTerm (cfg.baseA + 6) 64 ∨
      (cfg.w.withOpk = true ∧ s = randTerm 26 64) ∨ SafeTerm cfg s :=
  iff_of_eq (composedRec_kemPk (safeTermSpec cfg).toComposedRecSpec s)
def_st2 safeTerm_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) pk entropy composedRec_kemEncap
def_st2 safeTerm_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) pk entropy composedRec_kemSS
theorem safeTerm_kemRej (cfg : ProjCfg) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔ (x.sk = randTerm 16 64 ∨ SafeTerm cfg x.sk) ∧ SafeTerm cfg x.cipher :=
  iff_of_eq (composedRec_kemRej (safeTermSpec cfg).toComposedRecSpec x)
theorem safeTerm_vk (cfg : ProjCfg) (s : DY.Bytes) :
    SafeTerm cfg (DY.Signature.vk s) ↔ SafeTerm cfg s :=
  iff_of_eq (composedRec_vk (safeTermSpec cfg).toComposedRecSpec s)
theorem safeTerm_sign (cfg : ProjCfg) (x : DY.Signature.Sign.SubF DY.Bytes) :
    SafeTerm cfg x.pack ↔
      x.pack = cfg.extraSigSpkA ∨ x.pack = cfg.extraSigPqA ∨
      (cfg.w.withOpk = true ∧ x.pack = extraSigOtB) ∨
      x.pack = bobSpkSigTerm ∨ x.pack = bobLrPqSigTerm ∨
      (x.sk ≠ randTerm 5 32 ∧ SafeTerm cfg x.sk ∧ SafeTerm cfg x.nonce ∧ SafeTerm cfg x.msg) :=
  iff_of_eq (composedRec_sign (safeTermSpec cfg).toComposedRecSpec x)
def_st2 safeTerm_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) authKey params composedRec_spqrInit
def_st2 safeTerm_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) st coins composedRec_spqrSendSt
def_st2 safeTerm_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) st coins composedRec_spqrSendKey
def_st2 safeTerm_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) st coins composedRec_spqrSendMsg
def_st2 safeTerm_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) st msg composedRec_spqrRecvSt
def_st2 safeTerm_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) st msg composedRec_spqrRecvKey
def_st3 safeTerm_spqrChainKey (DY.Spqr.ChainKey.SubF DY.Bytes)
  authKey params idx composedRec_spqrChainKey
def_st3 safeTerm_trWire (DY.TrWire.TrWireMsg.SubF DY.Bytes)
  senderRatchetKey ciphertext pqRatchet composedRec_trWire

/-! ## 4. Forward Projection `projTerm` -/

/-- Edge-case predicate: a non-setup KEM secret whose `gamma` collides with `fillFresh 16 64`. -/
@[expose] noncomputable def isFillKemPk (cfg : ProjCfg) (sk : DY.Bytes) : Prop :=
  sk ≠ randTerm 16 64 ∧
  gamma cfg.interp cfg.SN cfg.gN sk = fillFresh 16 64 ∧
  realKemPk (fillFresh 16 64) ≠ cfg.w.kyberPk

/-- Edge-case predicate: a non-setup KEM rejection secret whose `gamma` collides with `fillFresh 16 64`. -/
@[expose] noncomputable def isFillKemRej (cfg : ProjCfg) (sk : DY.Bytes) : Prop :=
  sk ≠ randTerm 16 64 ∧
  gamma cfg.interp cfg.SN cfg.gN sk = fillFresh 16 64

/-- Edge-case predicate: a non-setup signing nonce whose `gamma` collides with `fillFresh 11/17 64`. -/
@[expose] noncomputable def isFillSign (cfg : ProjCfg) (nonce : DY.Bytes) : Prop :=
  nonce ≠ randTerm 11 64 ∧ nonce ≠ randTerm 17 64 ∧
  (gamma cfg.interp cfg.SN cfg.gN nonce = fillFresh 11 64 ∨
   gamma cfg.interp cfg.SN cfg.gN nonce = fillFresh 17 64)

open Classical in
private noncomputable def projTermSpec (cfg : ProjCfg) : ComposedHomSpec where
  onDhPk x rec :=
    if x.sk = randTerm cfg.baseA 32 then cfg.tSpkA
    else DY.DiffieHellman.dhPk (rec x.sk)
  onDh x rec :=
    if x.sk = randTerm cfg.baseA 32 then
      match h : x.pk.view? DY.DiffieHellman.DhPk.SubF with
      | some { sk := s } =>
        have hs : sizeOf s ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
          have hv := DY.Bytes.sizeOf_view DY.DiffieHellman.DhPk.SubF x.pk
          rw [h] at hv
          simp only [DY.ALaCarte.FunctorSizeOf.sizeOf] at hv ⊢
          omega
        DY.DiffieHellman.dh cfg.tSpkA (rec s hs)
      | none => DY.DiffieHellman.dh (rec x.pk) (rec x.sk)
    else
      DY.DiffieHellman.dh (rec x.pk) (rec x.sk)
  onKemPk x rec :=
    if x.sk = randTerm (cfg.baseA + 6) 64 then cfg.tPqA
    else if cfg.w.withOpk = true ∧ x.sk = randTerm 26 64 then cfg.tOtB
    else if isFillKemPk cfg x.sk then
      tagTerm cfg.M (fillPayload x.pack) (realKemPk (fillFresh 16 64))
    else DY.PQKem.kemPk (rec x.sk)
  onKemRej x rec :=
    if isFillKemRej cfg x.sk then
      tagTerm cfg.M (fillPayload x.pack)
        (cfg.SN.kemDecap (gamma cfg.interp cfg.SN cfg.gN x.sk)
          (gamma cfg.interp cfg.SN cfg.gN x.cipher))
    else ({ sk := rec x.sk, cipher := rec x.cipher } : DY.PQKem.RejKey.SubF DY.Bytes).pack
  onSign x rec :=
    if x.pack = cfg.extraSigSpkA then cfg.tSigSpkA
    else if x.pack = cfg.extraSigPqA then cfg.tSigPqA
    else if cfg.w.withOpk = true ∧ x.pack = extraSigOtB then cfg.tSigOtB
    else if isFillSign cfg x.nonce then
      tagTerm cfg.M (fillPayload x.pack)
        (cfg.SN.sign (gamma cfg.interp cfg.SN cfg.gN x.sk)
          (gamma cfg.interp cfg.SN cfg.gN x.nonce)
          (gamma cfg.interp cfg.SN cfg.gN x.msg))
    else DY.Signature.sign (rec x.sk) (rec x.nonce) (rec x.msg)

/-- Forward projection mapping `keygen` symbolic terms to legacy symbolic terms while preserving
`gamma`, `Bytes.length`, algebraic operations, and injectivity on safe terms of depth `≤ cfg.M`. -/
noncomputable def projTerm (cfg : ProjCfg) (t : DY.Bytes) : DY.Bytes :=
  composedHom (projTermSpec cfg) t

local macro "def_hom_std " fn:term "| " sp:term "| "
    nRand:ident nLit:ident nKdf:ident nSym:ident nTr:ident nVar:ident
    nKE:ident nKS:ident nVk:ident nSI:ident nSS:ident nSK:ident nSM:ident
    nRS:ident nRK:ident nSC:ident nTW:ident : command => `(
  theorem $nRand (x : DY.Random.Random DY.Bytes) : $fn x.pack = x.pack :=
    composedRec_rand ($sp).toComposedRecSpec x
  theorem $nLit (x : DY.Literal.Literal.SubF DY.Bytes) : $fn x.pack = x.pack :=
    composedRec_lit ($sp).toComposedRecSpec x
  theorem $nKdf (s i : DY.Bytes) :
      $fn (DY.KdfExtract.kdfExtract s i) = DY.KdfExtract.kdfExtract ($fn s) ($fn i) :=
    composedRec_kdf ($sp).toComposedRecSpec s i
  theorem $nSym (k i m : DY.Bytes) :
      $fn (DY.SymEnc.symEnc k i m) = DY.SymEnc.symEnc ($fn k) ($fn i) ($fn m) :=
    composedRec_sym ($sp).toComposedRecSpec k i m
  theorem $nTr (a : DY.Bytes) : $fn (DY.Trunc.trunc8 a) = DY.Trunc.trunc8 ($fn a) :=
    composedRec_trunc ($sp).toComposedRecSpec a
  theorem $nVar (x : DY.X25519.Variant.SubF DY.Bytes) :
      $fn x.pack = ({ x with key := $fn x.key } : DY.X25519.Variant.SubF DY.Bytes).pack :=
    composedRec_var ($sp).toComposedRecSpec x
  theorem $nKE (x : DY.PQKem.Encap.SubF DY.Bytes) :
      $fn x.pack = ({ pk := $fn x.pk, entropy := $fn x.entropy } :
        DY.PQKem.Encap.SubF DY.Bytes).pack :=
    composedRec_kemEncap ($sp).toComposedRecSpec x
  theorem $nKS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
      $fn x.pack = ({ pk := $fn x.pk, entropy := $fn x.entropy } :
        DY.PQKem.SharedSecret.SubF DY.Bytes).pack :=
    composedRec_kemSS ($sp).toComposedRecSpec x
  theorem $nVk (s : DY.Bytes) : $fn (DY.Signature.vk s) = DY.Signature.vk ($fn s) :=
    composedRec_vk ($sp).toComposedRecSpec s
  theorem $nSI (x : DY.Spqr.InitState.SubF DY.Bytes) :
      $fn x.pack = ({ authKey := $fn x.authKey, params := $fn x.params } :
        DY.Spqr.InitState.SubF DY.Bytes).pack :=
    composedRec_spqrInit ($sp).toComposedRecSpec x
  theorem $nSS (x : DY.Spqr.SendState.SubF DY.Bytes) :
      $fn x.pack = ({ st := $fn x.st, coins := $fn x.coins } :
        DY.Spqr.SendState.SubF DY.Bytes).pack :=
    composedRec_spqrSendSt ($sp).toComposedRecSpec x
  theorem $nSK (x : DY.Spqr.SendKey.SubF DY.Bytes) :
      $fn x.pack = ({ st := $fn x.st, coins := $fn x.coins } :
        DY.Spqr.SendKey.SubF DY.Bytes).pack :=
    composedRec_spqrSendKey ($sp).toComposedRecSpec x
  theorem $nSM (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
      $fn x.pack = ({ st := $fn x.st, coins := $fn x.coins } :
        DY.Spqr.SendMsg.SubF DY.Bytes).pack :=
    composedRec_spqrSendMsg ($sp).toComposedRecSpec x
  theorem $nRS (x : DY.Spqr.RecvState.SubF DY.Bytes) :
      $fn x.pack = ({ st := $fn x.st, msg := $fn x.msg } :
        DY.Spqr.RecvState.SubF DY.Bytes).pack :=
    composedRec_spqrRecvSt ($sp).toComposedRecSpec x
  theorem $nRK (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
      $fn x.pack = ({ st := $fn x.st, msg := $fn x.msg } :
        DY.Spqr.RecvKey.SubF DY.Bytes).pack :=
    composedRec_spqrRecvKey ($sp).toComposedRecSpec x
  theorem $nSC (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
      $fn x.pack = ({ authKey := $fn x.authKey, params := $fn x.params, idx := $fn x.idx } :
        DY.Spqr.ChainKey.SubF DY.Bytes).pack :=
    composedRec_spqrChainKey ($sp).toComposedRecSpec x
  theorem $nTW (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
      $fn x.pack = ({ x with
        senderRatchetKey := $fn x.senderRatchetKey,
        ciphertext := $fn x.ciphertext,
        pqRatchet := $fn x.pqRatchet } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack :=
    composedRec_trWire ($sp).toComposedRecSpec x)

section
variable (cfg : ProjCfg)
def_hom_std (projTerm cfg) | (projTermSpec cfg) |
  projTerm_rand projTerm_lit projTerm_kdf projTerm_sym projTerm_trunc projTerm_var
  projTerm_kemEncap projTerm_kemSS projTerm_vk projTerm_spqrInit projTerm_spqrSendSt
  projTerm_spqrSendKey projTerm_spqrSendMsg projTerm_spqrRecvSt projTerm_spqrRecvKey
  projTerm_spqrChainKey projTerm_trWire
end

theorem projTerm_concat (cfg : ProjCfg) (l r : DY.Bytes) :
    projTerm cfg (DY.Concat.concat l r) = DY.Concat.concat (projTerm cfg l) (projTerm cfg r) :=
  composedRec_concat (projTermSpec cfg).toComposedRecSpec l r

theorem projTerm_dhPk (cfg : ProjCfg) (s : DY.Bytes) :
    projTerm cfg (DY.DiffieHellman.dhPk s) =
      if s = randTerm cfg.baseA 32 then cfg.tSpkA
      else DY.DiffieHellman.dhPk (projTerm cfg s) :=
  composedRec_dhPk (projTermSpec cfg).toComposedRecSpec s

theorem projTerm_dh_pack (cfg : ProjCfg) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    projTerm cfg x.pack =
      if x.sk = randTerm cfg.baseA 32 then
        match x.pk.view? DY.DiffieHellman.DhPk.SubF with
        | some { sk := s } => DY.DiffieHellman.dh cfg.tSpkA (projTerm cfg s)
        | none => DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk)
      else DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk) := by
  have h := composedRec_dh_pack (projTermSpec cfg).toComposedRecSpec x
  change projTerm cfg x.pack = _ at h
  rw [h]
  change (if x.sk = randTerm cfg.baseA 32 then
      match h : x.pk.view? DY.DiffieHellman.DhPk.SubF with
      | some { sk := s } => DY.DiffieHellman.dh cfg.tSpkA (projTerm cfg s)
      | none => DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk)
    else DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk)) = _
  split
  · split <;> simp [*]
  · rfl

open Classical in
theorem projTerm_kemPk (cfg : ProjCfg) (s : DY.Bytes) :
    projTerm cfg (DY.PQKem.kemPk s) =
      if s = randTerm (cfg.baseA + 6) 64 then cfg.tPqA
      else if cfg.w.withOpk = true ∧ s = randTerm 26 64 then cfg.tOtB
      else if isFillKemPk cfg s then
        tagTerm cfg.M (fillPayload (DY.PQKem.kemPk s)) (realKemPk (fillFresh 16 64))
      else DY.PQKem.kemPk (projTerm cfg s) :=
  composedRec_kemPk (projTermSpec cfg).toComposedRecSpec s

open Classical in
theorem projTerm_kemRej (cfg : ProjCfg) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    projTerm cfg x.pack =
      if isFillKemRej cfg x.sk then
        tagTerm cfg.M (fillPayload x.pack)
          (cfg.SN.kemDecap (gamma cfg.interp cfg.SN cfg.gN x.sk)
            (gamma cfg.interp cfg.SN cfg.gN x.cipher))
      else ({ sk := projTerm cfg x.sk, cipher := projTerm cfg x.cipher } :
        DY.PQKem.RejKey.SubF DY.Bytes).pack :=
  composedRec_kemRej (projTermSpec cfg).toComposedRecSpec x

open Classical in
theorem projTerm_sign (cfg : ProjCfg) (x : DY.Signature.Sign.SubF DY.Bytes) :
    projTerm cfg x.pack =
      if x.pack = cfg.extraSigSpkA then cfg.tSigSpkA
      else if x.pack = cfg.extraSigPqA then cfg.tSigPqA
      else if cfg.w.withOpk = true ∧ x.pack = extraSigOtB then cfg.tSigOtB
      else if isFillSign cfg x.nonce then
        tagTerm cfg.M (fillPayload x.pack)
          (cfg.SN.sign (gamma cfg.interp cfg.SN cfg.gN x.sk)
            (gamma cfg.interp cfg.SN cfg.gN x.nonce)
            (gamma cfg.interp cfg.SN cfg.gN x.msg))
      else DY.Signature.sign (projTerm cfg x.sk) (projTerm cfg x.nonce) (projTerm cfg x.msg) :=
  composedRec_sign (projTermSpec cfg).toComposedRecSpec x

/-! ## 5. Left Inverse `unprojTerm` -/

/-- Recognizes the three term shapes (`kemPk` / `sign` / `kemRej`) that `projTerm` can wrap with `fillPayload`. -/
@[expose] def isFillTerm (u : DY.Bytes) : Prop :=
  (u.view? DY.PQKem.Pk.SubF).isSome ∨
  (u.view? DY.Signature.Sign.SubF).isSome ∨
  (u.view? DY.PQKem.RejKey.SubF).isSome

open Classical in
private noncomputable def unprojTermSpec (cfg : ProjCfg) (allowFill : DY.Bytes → Prop) :
    ComposedHomSpec where
  onConcat x rec :=
    if x.pack = cfg.tSpkA then cfg.extraPubSpkA
    else if x.pack = cfg.tSigSpkA then cfg.extraSigSpkA
    else if x.pack = cfg.tPqA then cfg.extraPubPqA
    else if x.pack = cfg.tSigPqA then cfg.extraSigPqA
    else if cfg.w.withOpk = true ∧ x.pack = cfg.tOtB then extraPubOtB
    else if cfg.w.withOpk = true ∧ x.pack = cfg.tSigOtB then extraSigOtB
    else
      match x.lhs.view? DY.Literal.Literal.SubF, x.rhs.view? DY.Concat.Concat.SubF with
      | some _, some { lhs := zp, rhs := pay } =>
        if zp = zeroPad cfg.M then
          match pay.view? DY.Concat.Concat.SubF with
          | some { lhs := tag1, rhs := zt } =>
            if tag1 = zeroPad 1 then
              if h : ∃ u, zeroTree u = zt ∧ isFillTerm u ∧ allowFill u then
                Classical.choose h
              else DY.Concat.concat (rec x.lhs) (rec x.rhs)
            else DY.Concat.concat (rec x.lhs) (rec x.rhs)
          | none => DY.Concat.concat (rec x.lhs) (rec x.rhs)
        else DY.Concat.concat (rec x.lhs) (rec x.rhs)
      | _, _ => DY.Concat.concat (rec x.lhs) (rec x.rhs)

/-- Left inverse of `projTerm cfg`, parameterized by `allowFill` (`fun _ => True` for injectivity
on all depth-bounded safe terms; `fun u => u.AttackerKnows trN` for reverse `AttackerKnows`). -/
noncomputable def unprojTerm (cfg : ProjCfg) (allowFill : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Bytes :=
  composedHom (unprojTermSpec cfg allowFill) t

section
variable (cfg : ProjCfg) (af : DY.Bytes → Prop)
def_hom_std (unprojTerm cfg af) | (unprojTermSpec cfg af) |
  unprojTerm_rand unprojTerm_lit unprojTerm_kdf unprojTerm_sym unprojTerm_trunc unprojTerm_var
  unprojTerm_kemEncap unprojTerm_kemSS unprojTerm_vk unprojTerm_spqrInit unprojTerm_spqrSendSt
  unprojTerm_spqrSendKey unprojTerm_spqrSendMsg unprojTerm_spqrRecvSt unprojTerm_spqrRecvKey
  unprojTerm_spqrChainKey unprojTerm_trWire
end

open Classical in
theorem unprojTerm_concat (cfg : ProjCfg) (af : DY.Bytes → Prop) (l r : DY.Bytes) :
    unprojTerm cfg af (DY.Concat.concat l r) =
      if DY.Concat.concat l r = cfg.tSpkA then cfg.extraPubSpkA
      else if DY.Concat.concat l r = cfg.tSigSpkA then cfg.extraSigSpkA
      else if DY.Concat.concat l r = cfg.tPqA then cfg.extraPubPqA
      else if DY.Concat.concat l r = cfg.tSigPqA then cfg.extraSigPqA
      else if cfg.w.withOpk = true ∧ DY.Concat.concat l r = cfg.tOtB then extraPubOtB
      else if cfg.w.withOpk = true ∧ DY.Concat.concat l r = cfg.tSigOtB then extraSigOtB
      else
        match l.view? DY.Literal.Literal.SubF, r.view? DY.Concat.Concat.SubF with
        | some _, some { lhs := zp, rhs := pay } =>
          if zp = zeroPad cfg.M then
            match pay.view? DY.Concat.Concat.SubF with
            | some { lhs := tag1, rhs := zt } =>
              if tag1 = zeroPad 1 then
                if h : ∃ u, zeroTree u = zt ∧ isFillTerm u ∧ af u then
                  Classical.choose h
                else DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
              else DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
            | none => DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
          else DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r)
        | _, _ => DY.Concat.concat (unprojTerm cfg af l) (unprojTerm cfg af r) :=
  composedRec_concat (unprojTermSpec cfg af).toComposedRecSpec l r

theorem unprojTerm_dhPk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    unprojTerm cfg af (DY.DiffieHellman.dhPk s) =
      DY.DiffieHellman.dhPk (unprojTerm cfg af s) :=
  composedRec_dhPk (unprojTermSpec cfg af).toComposedRecSpec s

theorem unprojTerm_dh_pack (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      DY.DiffieHellman.dh (unprojTerm cfg af x.pk) (unprojTerm cfg af x.sk) :=
  composedRec_dh_pack (unprojTermSpec cfg af).toComposedRecSpec x

theorem unprojTerm_kemPk (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : DY.Bytes) :
    unprojTerm cfg af (DY.PQKem.kemPk s) = DY.PQKem.kemPk (unprojTerm cfg af s) :=
  composedRec_kemPk (unprojTermSpec cfg af).toComposedRecSpec s

theorem unprojTerm_kemRej (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      ({ sk := unprojTerm cfg af x.sk, cipher := unprojTerm cfg af x.cipher } :
        DY.PQKem.RejKey.SubF DY.Bytes).pack :=
  composedRec_kemRej (unprojTermSpec cfg af).toComposedRecSpec x

theorem unprojTerm_sign (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (x : DY.Signature.Sign.SubF DY.Bytes) :
    unprojTerm cfg af x.pack =
      DY.Signature.sign (unprojTerm cfg af x.sk) (unprojTerm cfg af x.nonce)
        (unprojTerm cfg af x.msg) :=
  composedRec_sign (unprojTermSpec cfg af).toComposedRecSpec x

/-! ## 6. Projected Ghost `projGhost` -/

open Classical in
/-- Legacy `Ghost` derived from `cfg.gN`: remaps timestamps `(11, 16, 17)` to `fillFresh 11/16/17 64`
and pulls `addr` through `projTerm` on safe depth-bounded terms. -/
@[expose] noncomputable def projGhost (cfg : ProjCfg) : Ghost where
  σ ts sz :=
    if (ts, sz) = (11, 64) then fillFresh 11 64
    else if (ts, sz) = (16, 64) then fillFresh 16 64
    else if (ts, sz) = (17, 64) then fillFresh 17 64
    else cfg.gN.σ ts sz
  addr w' :=
    if h : ∃ w, SafeTerm cfg w ∧ termDepth w ≤ cfg.M ∧ projTerm cfg w = w' then
      cfg.gN.addr (Classical.choose h)
    else []

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
