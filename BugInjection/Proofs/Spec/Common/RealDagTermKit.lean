/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealSafeMemoKit -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.Comparse
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Shared DAG-Certified `DagAt` / `DagBytes` & `MemoOKP` Combinator Kit (`RealDagTermKit.lean`)

Factors out the recurring real-primitive DAG evaluation, opaque-symbol, `Comparse` serialization,
suffix-exclusion, and 3-way `¬ MemoCollisionOn` machinery shared across real-primitive DAG and
keygen shift-lift proof modules.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Common.RealDagTermKit

unseal DY.Bytes
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open ByteSpecs (hmacWith)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Refinement
  (aesCbcEncryptSymbol sha256CompressFunction x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet (RecvChain TRState)
open DY.Libsignal.Composed.Refinement
  (ConcretizedTerm Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup VisEntry
   assumedInjective clamp concretizeAll concretizeDh concretizeDhPk concretizeKdf
   concretizeKemEncap concretizeKemPk concretizeKemSS concretizeRandom concretizeSpqrChainKey
   concretizeSpqrInit concretizeSpqrRecvState concretizeSpqrSendKey concretizeSpqrSendMsg
   concretizeSpqrSendState concretizeSym gamma gamma' litOf node ofByteArray opaqueNode
   plaintextTerms prefixTerms principalTerms randTerm spqrKeyBytes storedSecrets storedStates
   trWireBytes)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dh_pack_real gamma'_litOf gamma'_literalToBytes
   gamma'_randTerm_nz gamma'_randTerm_zero gamma'_trWireMsg gamma'_trunc8 gamma_concat
   hmacSha256Fast hmacSha256Fast_eq_real interp_aesEnc_real interp_x25519Dh_real
   interp_x25519Pub_real x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit (MemoOKP memoP_lit_short)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq ai_lit_pack_eq concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge slowNat_serialize_succ slowNat_serialize_zero
   slowString_serialize_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
  (bool_serialize_singleton_head uint32_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)

/-! ## 1. `DagAt` / `DagBytes` and Per-Constructor Rules -/

/-- Bytes + shape + `MemoOKP` invariant shared by all DAG `TermAt` predicates. -/
@[expose] def DagAt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (P : DY.Bytes × DY.Bytes × HwBytes → Prop) (bs : HwBytes) (sh t : DY.Bytes) : Prop :=
  (gamma' interp S g t).bytes = bs ∧ (gamma' interp S g t).shape = sh ∧ MemoOKP interp S g P t

/-- Bytes + `MemoOKP` invariant (for DAG proofs that do not track symbolic shapes). -/
@[expose] def DagBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (P : DY.Bytes × DY.Bytes × HwBytes → Prop) (bs : HwBytes) (t : DY.Bytes) : Prop :=
  (gamma' interp S g t).bytes = bs ∧ MemoOKP interp S g P t

theorem literalToBytes_eq_litOf (ba : ByteArray) :
    DY.Literal.literalToBytes ba = litOf (ofByteArray ba) := by
  rcases ba with ⟨⟨lst⟩⟩
  have hl : (lst.map UInt8.toBitVec).map UInt8.ofBitVec = lst := by
    induction lst with | nil => rfl | cons _ _ ih => simp [ih]
  dsimp only [DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes, litOf, ofByteArray]
  rw [hl]

theorem interp_kyberEncaps_row0 {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    interp kyberEncapsSymbol [compKyberPk, compKyberE0] = some (compKyberCt0 ++ compKyberSs0) := by
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, by decide⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have hrow := compKyberRow0_encaps_decaps.1
  rw [show (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 from
        congrArg Prod.fst hrow,
      show (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 from
        congrArg Prod.snd hrow] at henc
  exact henc

theorem gamma'_litOf_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (bs : HwBytes) :
    gamma' interp S g (litOf bs) = node bs (litOf bs) (litOf bs) [] :=
  gamma'_litOf interp S g bs

private theorem dh_dhPk_unfold (sk1 sk2 : DY.Bytes) :
    DY.DiffieHellman.dh (dhPk sk1) sk2 =
      if sk2 ≤ sk1 then
        ({ pk := dhPk sk1, sk := sk2 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := dhPk sk2, sk := sk1 } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh,
    dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack]

private theorem mem_cs1 {α : Type} {Q : α → Prop} {a : α} (ha : Q a) : ∀ c ∈ [a], Q c := by
  intro _ hc; exact List.mem_singleton.mp hc ▸ ha

private theorem mem_cs2 {α : Type} {Q : α → Prop} {a b : α} (ha : Q a) (hb : Q b) :
    ∀ c ∈ [a, b], Q c := by
  intro _ hc; exact (List.mem_cons.mp hc).elim (· ▸ ha) (mem_cs1 hb _)

private theorem mem_cs3 {α : Type} {Q : α → Prop} {a b d : α} (ha : Q a) (hb : Q b) (hd : Q d) :
    ∀ c ∈ [a, b, d], Q c := by
  intro _ hc; exact (List.mem_cons.mp hc).elim (· ▸ ha) (mem_cs2 hb hd _)

theorem x25519Dh_comm_real {interp : ExternInterpretation}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {bs1 bs2 bsPk1 bsPk2 bsOut : HwBytes}
    (h1 : bs1.length = 32) (h2 : bs2.length = 32)
    (hpk1 : x25519PubBytesFast bs1 = bsPk1) (hpk2 : x25519PubBytesFast bs2 = bsPk2)
    (hdh : x25519DhBytesFast bs2 bsPk1 = bsOut) :
    x25519DhBytesFast bs1 bsPk2 = bsOut := by
  rw [← hpk2, ← interp_x25519Dh_real hReal h1 (x25519PubBytesFast_length _),
    ← interp_x25519Pub_real hReal h2,
    hc.1.x25519_agreement_commutes (clamp bs1) (clamp bs2),
    interp_x25519Pub_real hReal h1,
    interp_x25519Dh_real hReal h2 (x25519PubBytesFast_length _), hpk1, hdh]

section DagCore
variable {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
  {P : DY.Bytes × DY.Bytes × HwBytes → Prop}

theorem gamma'_plaintext_eq {ts : Nat} {pt : HwBytes} (hσ : g.σ ts 32 = pt) :
    gamma' interp S g (randTerm ts 32) = node pt (randTerm ts 32) (randTerm ts 32) [] := by
  rw [gamma'_randTerm_nz interp S g (by decide), hσ]

theorem memoP_of_node {bsRaw : HwBytes} {t shRaw : DY.Bytes} {cs : List ConcretizedTerm}
    (hg : gamma' interp S g t = node bsRaw t shRaw cs)
    (hself : P (t, shRaw, bsRaw)) (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, P x) :
    MemoOKP interp S g P t := fun x hx => by
  rw [hg] at hx; dsimp only [node] at hx
  rcases List.mem_cons.mp hx with rfl | hsub
  · exact hself
  · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hsub; exact hcs c hc x hxc

theorem dagAt_of_node {bsRaw bsOut : HwBytes} {t shRaw shOut : DY.Bytes}
    {cs : List ConcretizedTerm}
    (hg : gamma' interp S g t = node bsRaw t shRaw cs)
    (hbs : bsRaw = bsOut) (hsh : shRaw = shOut)
    (hself : P (t, shOut, bsOut)) (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, P x) :
    DagAt interp S g P bsOut shOut t :=
  ⟨by rw [hg, hbs]; rfl, by rw [hg, hsh]; rfl,
    memoP_of_node hg (by rw [hbs, hsh]; exact hself) hcs⟩

theorem dagBytes_of_node {bsRaw bsOut : HwBytes} {t shRaw : DY.Bytes}
    {cs : List ConcretizedTerm}
    (hg : gamma' interp S g t = node bsRaw t shRaw cs)
    (hbs : bsRaw = bsOut) (hself : P (t, shRaw, bsOut)) (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, P x) :
    DagBytes interp S g P bsOut t :=
  let h := dagAt_of_node hg hbs rfl hself hcs; ⟨h.1, h.2.2⟩

theorem dagAt_litOf {bs bsOut : HwBytes} {shOut : DY.Bytes}
    (hbs : bs = bsOut) (hsh : litOf bs = shOut) (hself : P (litOf bs, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (litOf bs) :=
  dagAt_of_node (gamma'_litOf interp S g bs) hbs hsh hself (fun _ h => nomatch h)

theorem dagAt_lit {ba : ByteArray} {bsOut : HwBytes} {shOut : DY.Bytes}
    (hbs : ofByteArray ba = bsOut) (hsh : litOf (ofByteArray ba) = shOut)
    (hself : P (DY.Literal.literalToBytes ba, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.Literal.literalToBytes ba) :=
  dagAt_of_node (gamma'_literalToBytes interp S g ba) hbs
    ((literalToBytes_eq_litOf ba).trans hsh) hself (fun _ h => nomatch h)

theorem dagAt_rand {ts sz : Nat} {bsOut : HwBytes} {shOut : DY.Bytes}
    (hnz : sz ≠ 0) (hσ : g.σ ts sz = bsOut) (hsh : randTerm ts sz = shOut)
    (hself : P (randTerm ts sz, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (randTerm ts sz) :=
  dagAt_of_node (gamma'_randTerm_nz interp S g hnz) hσ hsh hself (fun _ h => nomatch h)

theorem dagAt_concat {bsL bsR bsOut : HwBytes} {shL shR shOut tl tr : DY.Bytes}
    (hl : DagAt interp S g P bsL shL tl) (hr : DagAt interp S g P bsR shR tr)
    (hbs : bsL ++ bsR = bsOut) (hsh : DY.Concat.concat shL shR = shOut)
    (hself : P (DY.Concat.concat tl tr, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.Concat.concat tl tr) :=
  dagAt_of_node (gamma'_concat interp S g tl tr)
    (by change (gamma' interp S g tl).bytes ++ (gamma' interp S g tr).bytes = bsOut
        rw [hl.1, hr.1, hbs])
    (by rw [hl.2.1, hr.2.1, hsh]) hself (mem_cs2 hl.2.2 hr.2.2)

theorem dagAt_dhPk_interp {bsSk bsOut : HwBytes} {shSk shOut sk : DY.Bytes}
    (hsk : DagAt interp S g P bsSk shSk sk)
    (heval : (interp x25519PublicKeySymbol [clamp bsSk]).getD [] = bsOut)
    (hsh : dhPk shSk = shOut) (hself : P (dhPk sk, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (dhPk sk) :=
  dagAt_of_node
    (DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes))
    (by change (interp x25519PublicKeySymbol [clamp (gamma' interp S g sk).bytes]).getD [] = bsOut
        rw [hsk.1, heval])
    (by change dhPk (gamma' interp S g sk).shape = shOut; rw [hsk.2.1, hsh])
    hself (mem_cs1 hsk.2.2)

theorem dagAt_dhPk_real (hReal : RealPrimsMatch interp)
    {bsSk bsOut : HwBytes} {shSk shOut sk : DY.Bytes}
    (hsk : DagAt interp S g P bsSk shSk sk) (hlen : bsSk.length = 32)
    (hbs : x25519PubBytesFast bsSk = bsOut) (hsh : dhPk shSk = shOut)
    (hself : P (dhPk sk, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (dhPk sk) :=
  dagAt_dhPk_interp hsk (by rw [interp_x25519Pub_real hReal hlen, hbs]) hsh hself

theorem dagAt_dh_dhPk_interp {bs1 bsPk1 bs2 bsPk2 bsOut : HwBytes} {shOut sk1 sk2 : DY.Bytes}
    (hs1 : DagAt interp S g P bs1 sk1 sk1)
    (hp1 : DagAt interp S g P bsPk1 (dhPk sk1) (dhPk sk1))
    (hs2 : DagAt interp S g P bs2 sk2 sk2)
    (hp2 : DagAt interp S g P bsPk2 (dhPk sk2) (dhPk sk2))
    (heval12 : (interp x25519AgreementSymbol [clamp bs2, bsPk1]).getD [] = bsOut)
    (heval21 : (interp x25519AgreementSymbol [clamp bs1, bsPk2]).getD [] = bsOut)
    (hsh : DY.DiffieHellman.dh (dhPk sk1) sk2 = shOut)
    (hself : P (DY.DiffieHellman.dh (dhPk sk1) sk2, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.DiffieHellman.dh (dhPk sk1) sk2) := by
  have step : ∀ {tpk tsk : DY.Bytes} {bsPk bsSk : HwBytes},
      DagAt interp S g P bsPk tpk tpk → DagAt interp S g P bsSk tsk tsk →
      (interp x25519AgreementSymbol [clamp bsSk, bsPk]).getD [] = bsOut →
      ({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack = shOut →
      P (({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack, shOut, bsOut) →
      DagAt interp S g P bsOut shOut
        (({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :=
    fun {tpk tsk bsPk bsSk} hpk hsk hev hsh' hs =>
      dagAt_of_node
        (DY.Bytes.rec_eq (concretizeDh interp) (concretizeAll interp S g)
          ({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes))
        (by change (interp x25519AgreementSymbol
              [clamp (gamma' interp S g tsk).bytes, (gamma' interp S g tpk).bytes]).getD [] = bsOut
            rw [hsk.1, hpk.1, hev])
        (by change ({ pk := (gamma' interp S g tpk).shape, sk := (gamma' interp S g tsk).shape } :
              DY.DiffieHellman.Dh.SubF DY.Bytes).pack = shOut
            rw [hpk.2.1, hsk.2.1, hsh'])
        hs (mem_cs2 hpk.2.2 hsk.2.2)
  rw [dh_dhPk_unfold] at hsh hself ⊢
  by_cases hle : sk2 ≤ sk1 <;> simp only [hle, ↓reduceIte] at hsh hself ⊢
  · exact step hp1 hs2 heval12 hsh hself
  · exact step hp2 hs1 heval21 hsh hself

theorem dagAt_dh_dhPk_real (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {bs1 bsPk1 bs2 bsPk2 bsOut : HwBytes} {shOut sk1 sk2 : DY.Bytes}
    (h1 : bs1.length = 32) (h2 : bs2.length = 32)
    (hpk1 : x25519PubBytesFast bs1 = bsPk1) (hpk2 : x25519PubBytesFast bs2 = bsPk2)
    (hdh : x25519DhBytesFast bs2 bsPk1 = bsOut)
    (hs1 : DagAt interp S g P bs1 sk1 sk1)
    (hp1 : DagAt interp S g P bsPk1 (dhPk sk1) (dhPk sk1))
    (hs2 : DagAt interp S g P bs2 sk2 sk2)
    (hp2 : DagAt interp S g P bsPk2 (dhPk sk2) (dhPk sk2))
    (hsh : DY.DiffieHellman.dh (dhPk sk1) sk2 = shOut)
    (hself : P (DY.DiffieHellman.dh (dhPk sk1) sk2, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.DiffieHellman.dh (dhPk sk1) sk2) :=
  dagAt_dh_dhPk_interp hs1 hp1 hs2 hp2
    (by rw [interp_x25519Dh_real hReal h2 (hpk1 ▸ x25519PubBytesFast_length _), hdh])
    (by rw [interp_x25519Dh_real hReal h1 (hpk2 ▸ x25519PubBytesFast_length _),
            x25519Dh_comm_real hc hReal h1 h2 hpk1 hpk2 hdh])
    hsh hself

theorem dagAt_kdf_interp {bsA bsB bsOut : HwBytes} {shA shB shOut a b : DY.Bytes}
    (ha : DagAt interp S g P bsA shA a) (hb : DagAt interp S g P bsB shB b)
    (heval : hmacWith (sha256CompressFunction interp) bsA bsB = bsOut)
    (hsh : DY.KdfExtract.kdfExtract shA shB = shOut)
    (hself : P (DY.KdfExtract.kdfExtract a b, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.KdfExtract.kdfExtract a b) :=
  dagAt_of_node
    (DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)
      ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes))
    (by change hmacWith (sha256CompressFunction interp)
          (gamma' interp S g a).bytes (gamma' interp S g b).bytes = bsOut
        rw [ha.1, hb.1, heval])
    (by change DY.KdfExtract.kdfExtract (gamma' interp S g a).shape (gamma' interp S g b).shape = shOut
        rw [ha.2.1, hb.2.1, hsh])
    hself (mem_cs2 ha.2.2 hb.2.2)

theorem dagAt_kdf_real (hReal : RealPrimsMatch interp)
    {bsA bsB bsOut : HwBytes} {shA shB shOut a b : DY.Bytes}
    (ha : DagAt interp S g P bsA shA a) (hb : DagAt interp S g P bsB shB b)
    (hbs : hmacSha256Fast bsA bsB = bsOut) (hsh : DY.KdfExtract.kdfExtract shA shB = shOut)
    (hself : P (DY.KdfExtract.kdfExtract a b, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.KdfExtract.kdfExtract a b) :=
  dagAt_kdf_interp ha hb (by rw [hmacSha256Fast_eq_real hReal, hbs]) hsh hself

theorem dagAt_trunc8 {bsA bsOut : HwBytes} {shA shOut a : DY.Bytes}
    (ha : DagAt interp S g P bsA shA a)
    (hbs : bsA.take 8 = bsOut) (hsh : DY.Trunc.trunc8 shA = shOut)
    (hself : P (DY.Trunc.trunc8 a, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.Trunc.trunc8 a) :=
  dagAt_of_node (gamma'_trunc8 interp S g a)
    (by change (gamma' interp S g a).bytes.take 8 = bsOut; rw [ha.1, hbs])
    (by rw [ha.2.1, hsh]) hself (mem_cs1 ha.2.2)

theorem dagAt_symEncPt_interp {bsK bsIv ptBs bsOut : HwBytes}
    {shK shIv shOut k iv : DY.Bytes} {ptTs : Nat}
    (hk : DagAt interp S g P bsK shK k) (hiv : DagAt interp S g P bsIv shIv iv)
    (hσ : g.σ ptTs 32 = ptBs) (hpt_m : MemoOKP interp S g P (randTerm ptTs 32))
    (heval : (interp aesCbcEncryptSymbol [ptBs, bsK, bsIv.take 16]).getD [] = bsOut)
    (hsh : DY.SymEnc.symEnc shK shIv (randTerm ptTs 32) = shOut)
    (hself : P (DY.SymEnc.symEnc k iv (randTerm ptTs 32), shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) := by
  have hpt_g := gamma'_plaintext_eq (interp := interp) (S := S) hσ
  exact dagAt_of_node
    (DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)
      ({ key := k, iv := iv, msg := randTerm ptTs 32 } : DY.SymEnc.Enc.SubF DY.Bytes))
    (by change (interp aesCbcEncryptSymbol [(gamma' interp S g (randTerm ptTs 32)).bytes,
          (gamma' interp S g k).bytes, (gamma' interp S g iv).bytes.take 16]).getD [] = bsOut
        rw [hpt_g, hk.1, hiv.1]; exact heval)
    (by change DY.SymEnc.symEnc (gamma' interp S g k).shape (gamma' interp S g iv).shape
          (gamma' interp S g (randTerm ptTs 32)).shape = shOut
        rw [hpt_g, hk.2.1, hiv.2.1]; exact hsh)
    hself (mem_cs3 hk.2.2 hiv.2.2 hpt_m)

theorem dagAt_symEncPt_real (hReal : RealPrimsMatch interp)
    {bsK bsIv ptBs bsOut : HwBytes} {shK shIv shOut k iv : DY.Bytes} {ptTs : Nat}
    (hk : DagAt interp S g P bsK shK k) (hiv : DagAt interp S g P bsIv shIv iv)
    (hk32 : bsK.length = 32) (hiv16 : 16 ≤ bsIv.length)
    (hσ : g.σ ptTs 32 = ptBs) (hpt_m : MemoOKP interp S g P (randTerm ptTs 32))
    (hbs : aesCbcEncryptFast bsK bsIv ptBs = bsOut)
    (hsh : DY.SymEnc.symEnc shK shIv (randTerm ptTs 32) = shOut)
    (hself : P (DY.SymEnc.symEnc k iv (randTerm ptTs 32), shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.SymEnc.symEnc k iv (randTerm ptTs 32)) :=
  dagAt_symEncPt_interp hk hiv hσ hpt_m
    (by rw [interp_aesEnc_real hReal hk32 hiv16, hbs]) hsh hself

theorem dagAt_trWire {ver : UInt8} {cnt prev : UInt32} {ev : DY.TrWire.EncodingVariation}
    {bsRk bsCt bsPq addr bsOut : HwBytes} {shRk shCt shPq shOut trk tct tpq : DY.Bytes}
    (hrk : DagAt interp S g P bsRk shRk trk) (hct : DagAt interp S g P bsCt shCt tct)
    (hpq : DagAt interp S g P bsPq shPq tpq)
    (haddr : g.addr (DY.TrWire.trWireMsg ver trk cnt prev tct tpq ev) = addr)
    (hbs : trWireBytes addr ev
      { version := ver.toNat, ratchetKey := bsRk, counter := cnt.toNat,
        previousCounter := prev.toNat, ciphertext := bsCt } bsPq = bsOut)
    (hsh : DY.TrWire.trWireMsg ver shRk cnt prev shCt shPq
      { ev with fields := .extra 6 (.bytes addr) 0 0 :: ev.fields } = shOut)
    (hself : P (DY.TrWire.trWireMsg ver trk cnt prev tct tpq ev, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.TrWire.trWireMsg ver trk cnt prev tct tpq ev) :=
  dagAt_of_node (gamma'_trWireMsg interp S g ver trk cnt prev tct tpq ev)
    (by change trWireBytes (g.addr _) ev
          { version := ver.toNat, ratchetKey := (gamma' interp S g trk).bytes,
            counter := cnt.toNat, previousCounter := prev.toNat,
            ciphertext := (gamma' interp S g tct).bytes } (gamma' interp S g tpq).bytes = bsOut
        rw [haddr, hrk.1, hct.1, hpq.1, hbs])
    (by rw [haddr, hrk.2.1, hct.2.1, hpq.2.1, hsh])
    hself (mem_cs3 hrk.2.2 hct.2.2 hpq.2.2)

theorem dagAt_kemEncap_interp {bsPk bsE bsOut : HwBytes} {shPk shE shOut pk e : DY.Bytes}
    (hpk : DagAt interp S g P bsPk shPk pk) (he : DagAt interp S g P bsE shE e)
    (helen : bsE.length = 32)
    (heval : ((interp kyberEncapsSymbol [bsPk, bsE]).getD []).take 1568 = bsOut)
    (hsh : (DY.PQKem.kemEncap shPk shE).1 = shOut)
    (hself : P ((DY.PQKem.kemEncap pk e).1, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.PQKem.kemEncap pk e).1 := by
  have hg' := DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)
    ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes)
  have hlen : (gamma' interp S g e).bytes.length = 32 := he.1 ▸ helen
  change gamma' interp S g (DY.PQKem.kemEncap pk e).1 =
    (if (gamma' interp S g e).bytes.length = 32 then _ else _) at hg'
  simp only [hlen, ↓reduceIte] at hg'
  exact dagAt_of_node hg'
    (by change ((interp kyberEncapsSymbol [(gamma' interp S g pk).bytes,
          (gamma' interp S g e).bytes]).getD []).take 1568 = bsOut; rw [hpk.1, he.1, heval])
    (by change (DY.PQKem.kemEncap (gamma' interp S g pk).shape
          (gamma' interp S g e).shape).1 = shOut; rw [hpk.2.1, he.2.1, hsh])
    hself (mem_cs2 hpk.2.2 he.2.2)

theorem dagAt_kemSS_interp {bsPk bsE bsOut : HwBytes} {shPk shE shOut pk e : DY.Bytes}
    (hpk : DagAt interp S g P bsPk shPk pk) (he : DagAt interp S g P bsE shE e)
    (helen : bsE.length = 32)
    (heval : ((interp kyberEncapsSymbol [bsPk, bsE]).getD []).drop 1568 = bsOut)
    (hsh : (DY.PQKem.kemEncap shPk shE).2 = shOut)
    (hself : P ((DY.PQKem.kemEncap pk e).2, shOut, bsOut)) :
    DagAt interp S g P bsOut shOut (DY.PQKem.kemEncap pk e).2 := by
  have hg' := DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)
    ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes)
  have hlen : (gamma' interp S g e).bytes.length = 32 := he.1 ▸ helen
  change gamma' interp S g (DY.PQKem.kemEncap pk e).2 =
    (if (gamma' interp S g e).bytes.length = 32 then _ else _) at hg'
  simp only [hlen, ↓reduceIte] at hg'
  exact dagAt_of_node hg'
    (by change ((interp kyberEncapsSymbol [(gamma' interp S g pk).bytes,
          (gamma' interp S g e).bytes]).getD []).drop 1568 = bsOut; rw [hpk.1, he.1, heval])
    (by change (DY.PQKem.kemEncap (gamma' interp S g pk).shape
          (gamma' interp S g e).shape).2 = shOut; rw [hpk.2.1, he.2.1, hsh])
    hself (mem_cs2 hpk.2.2 he.2.2)

/-- Lifting a `DagBytes` hypothesis to `DagAt` using the term's own concrete shape. -/
theorem DagBytes.toDagAt {bs : HwBytes} {t : DY.Bytes} (h : DagBytes interp S g P bs t) :
    DagAt interp S g P bs (gamma' interp S g t).shape t :=
  ⟨h.1, rfl, h.2⟩

theorem dagBytes_dh_dhPk_real (hReal : RealPrimsMatch interp)
    {bs1 bsPk1 bs2 bsPk2 bsOut : HwBytes} {sk1 sk2 : DY.Bytes}
    (h1 : bs1.length = 32) (h2 : bs2.length = 32)
    (hp1Len : bsPk1.length = 32) (hp2Len : bsPk2.length = 32)
    (hdh12 : x25519DhBytesFast bs2 bsPk1 = bsOut)
    (hdh21 : x25519DhBytesFast bs1 bsPk2 = bsOut)
    (hs1 : DagBytes interp S g P bs1 sk1) (hp1 : DagBytes interp S g P bsPk1 (dhPk sk1))
    (hs2 : DagBytes interp S g P bs2 sk2) (hp2 : DagBytes interp S g P bsPk2 (dhPk sk2))
    (hself : ∀ sh, P (DY.DiffieHellman.dh (dhPk sk1) sk2, sh, bsOut)) :
    DagBytes interp S g P bsOut (DY.DiffieHellman.dh (dhPk sk1) sk2) := by
  have step : ∀ {tpk tsk : DY.Bytes} {bsPk bsSk : HwBytes},
      bsPk.length = 32 → bsSk.length = 32 → x25519DhBytesFast bsSk bsPk = bsOut →
      DagBytes interp S g P bsPk tpk → DagBytes interp S g P bsSk tsk →
      (∀ sh, P (({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack, sh, bsOut)) →
      DagBytes interp S g P bsOut
        (({ pk := tpk, sk := tsk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) :=
    fun hpL hsL hdh hpk hsk hs =>
      dagBytes_of_node
        (gamma'_dh_pack_real S g hReal
          (by change (gamma' interp S g _).bytes.length = 32; rw [hpk.1]; exact hpL)
          (by change (gamma' interp S g _).bytes.length = 32; rw [hsk.1]; exact hsL))
        (by change x25519DhBytesFast (gamma' interp S g _).bytes (gamma' interp S g _).bytes = _
            rw [hsk.1, hpk.1, hdh])
        (hs _) (mem_cs2 hpk.2 hsk.2)
  rw [dh_dhPk_unfold] at hself ⊢
  by_cases hle : sk2 ≤ sk1 <;> simp only [hle, ↓reduceIte] at hself ⊢
  · exact step hp1Len h2 hdh12 hp1 hs2 hself
  · exact step hp2Len h1 hdh21 hp2 hs1 hself

/-! ## 2. Opaque-Node, `MemoOKP`, and `Comparse` Closure -/

theorem memoP_randTerm_zero (ts : Nat) : MemoOKP interp S g P (randTerm ts 0) := fun _ hx => by
  rw [gamma'_randTerm_zero] at hx; cases hx

theorem memoP_plaintext {ts : Nat} {pt : HwBytes}
    (hσ : g.σ ts 32 = pt) (hself : P (randTerm ts 32, randTerm ts 32, pt)) :
    MemoOKP interp S g P (randTerm ts 32) :=
  memoP_of_node (gamma'_plaintext_eq hσ) hself (fun _ h => nomatch h)

theorem opaqueNode_props {t : DY.Bytes} {bs : HwBytes} {cs : List ConcretizedTerm}
    (hg : gamma' interp S g t = opaqueNode bs cs) (hcs : ∀ c ∈ cs, ∀ x ∈ c.memo, P x) :
    (gamma' interp S g t).shape = litOf (gamma interp S g t) ∧
    MemoOKP interp S g P t ∧ gamma interp S g t = bs := by
  refine ⟨by unfold gamma; rw [hg]; rfl, fun x hx => ?_, by unfold gamma; rw [hg]; rfl⟩
  rw [hg] at hx; dsimp only [opaqueNode] at hx
  obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx; exact hcs c hc x hxc

theorem opaque_kemPk {sk : DY.Bytes} (hsk : MemoOKP interp S g P sk) :
    (gamma' interp S g (DY.PQKem.kemPk sk)).shape = litOf (gamma interp S g (DY.PQKem.kemPk sk)) ∧
    MemoOKP interp S g P (DY.PQKem.kemPk sk) ∧
    gamma interp S g (DY.PQKem.kemPk sk) = S.kemPk (gamma interp S g sk) :=
  opaqueNode_props
    (DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g) ⟨sk⟩) (mem_cs1 hsk)

theorem opaque_spqrInit {a p : DY.Bytes}
    (ha : MemoOKP interp S g P a) (hp : MemoOKP interp S g P p) :
    MemoOKP interp S g P (DY.Spqr.spqrInit a p) ∧
    gamma interp S g (DY.Spqr.spqrInit a p) = S.init (gamma interp S g a) (gamma interp S g p) :=
  (opaqueNode_props
    (DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g) ⟨a, p⟩) (mem_cs2 ha hp)).2

theorem memoP_spqrSendState {st c : DY.Bytes}
    (hst : MemoOKP interp S g P st) (hc : MemoOKP interp S g P c) :
    MemoOKP interp S g P (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) :=
  (opaqueNode_props
    (DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g) ⟨st, c⟩)
    (mem_cs2 hst hc)).2.1

theorem memoP_spqrRecvState {st m : DY.Bytes}
    (hst : MemoOKP interp S g P st) (hm : MemoOKP interp S g P m) :
    MemoOKP interp S g P (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) :=
  (opaqueNode_props
    (DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll interp S g) ⟨st, m⟩)
    (mem_cs2 hst hm)).2.1

theorem opaque_spqrSendMsg {st c : DY.Bytes}
    (hst : MemoOKP interp S g P st) (hc : MemoOKP interp S g P c) :
    (gamma' interp S g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)).shape =
      litOf (gamma interp S g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)) ∧
    MemoOKP interp S g P (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) ∧
    gamma interp S g (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) =
      S.sendMsg (gamma interp S g st) (gamma interp S g c) :=
  opaqueNode_props
    (DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g) ⟨st, c⟩) (mem_cs2 hst hc)

theorem opaque_spqrChainKey {a p idx : DY.Bytes}
    (ha : MemoOKP interp S g P a) (hp : MemoOKP interp S g P p) (hidx : MemoOKP interp S g P idx) :
    (gamma' interp S g (DY.Spqr.spqrChainKey a p idx)).shape =
      litOf (gamma interp S g (DY.Spqr.spqrChainKey a p idx)) ∧
    MemoOKP interp S g P (DY.Spqr.spqrChainKey a p idx) ∧
    gamma interp S g (DY.Spqr.spqrChainKey a p idx) =
      spqrKeyBytes (S.chainKey (gamma interp S g a) (gamma interp S g p) (gamma interp S g idx)) ∧
    (gamma interp S g (DY.Spqr.spqrChainKey a p idx)).length = 32 := by
  have hg' : gamma' interp S g (DY.Spqr.spqrChainKey a p idx) =
      opaqueNode (spqrKeyBytes (S.chainKey (gamma' interp S g a).bytes
        (gamma' interp S g p).bytes (gamma' interp S g idx).bytes))
        [gamma' interp S g a, gamma' interp S g p, gamma' interp S g idx] :=
    DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g) ⟨a, p, idx⟩
  obtain ⟨hsh, hm, hgam⟩ := opaqueNode_props hg' (mem_cs3 ha hp hidx)
  exact ⟨hsh, hm, hgam, by rw [hgam]; simp [spqrKeyBytes]⟩

theorem memoP_spqrSend
    (hShort : ∀ x, assumedInjective x.1 = false → x.2.2.length < 8 → P x)
    {st coins : DY.Bytes} (hst : MemoOKP interp S g P st) (hc : MemoOKP interp S g P coins) :
    MemoOKP interp S g P (DY.Spqr.spqrSend st coins).1 ∧
    MemoOKP interp S g P (DY.Spqr.spqrSend st coins).2.1 ∧
    MemoOKP interp S g P (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨memoP_spqrSendState hst hc, ?_, (opaque_spqrSendMsg hst hc).2.1⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrSend; dsimp only; split
  · next authKey params hx =>
    rw [hx] at hpv; have hst' := hpv ▸ hst
    have hg0 : gamma' interp S g (DY.BytesView.pack ({ authKey := authKey, params := params } :
          DY.Spqr.InitState.SubF DY.Bytes)) =
        opaqueNode (S.init (gamma' interp S g authKey).bytes (gamma' interp S g params).bytes)
          [gamma' interp S g authKey, gamma' interp S g params] :=
      DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g) ⟨authKey, params⟩
    have ha : MemoOKP interp S g P authKey := fun x hx => hst' x (by rw [hg0]; simp [opaqueNode, hx])
    have hp : MemoOKP interp S g P params := fun x hx => hst' x (by rw [hg0]; simp [opaqueNode, hx])
    refine (opaque_spqrChainKey ha hp ?_).2.1
    cases DY.Spqr.spqrParamsDir? params with
    | none => exact memoP_lit_short hShort (by decide)
    | some d => cases d <;> exact memoP_lit_short hShort (by decide)
  · exact (opaqueNode_props
      (DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g) ⟨st, coins⟩)
      (mem_cs2 hst hc)).2.1

/-- Small 4-byte `UInt32` serialization values for `0, 1, 2` (either endianness). -/
abbrev IsU32Small (u : HwBytes) : Prop :=
  u = [0#8, 0#8, 0#8, 0#8] ∨ u = [0#8, 0#8, 0#8, 1#8] ∨ u = [1#8, 0#8, 0#8, 0#8] ∨
  u = [0#8, 0#8, 0#8, 2#8] ∨ u = [2#8, 0#8, 0#8, 0#8]

section WithQ
variable {Q : HwBytes → Prop}

theorem memoP_lit_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x) {ba : ByteArray}
    (hba : Q (ofByteArray ba)) :
    MemoOKP interp S g P (DY.Literal.literalToBytes ba) :=
  memoP_of_node (gamma'_literalToBytes interp S g ba) (hQ _ (ai_lit_pack_eq _) hba)
    (fun _ h => nomatch h)

theorem memoP_concat_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x) {tl tr : DY.Bytes}
    (hl : MemoOKP interp S g P tl) (hr : MemoOKP interp S g P tr)
    (hcat : Q (gamma interp S g tl ++ gamma interp S g tr)) :
    MemoOKP interp S g P (DY.Concat.concat tl tr) :=
  memoP_of_node (gamma'_concat interp S g tl tr) (hQ _ (ai_concat_eq tl tr) hcat) (mem_cs2 hl hr)

theorem memoP_mem_bool_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (h0 : Q [0#8]) (h1 : Q [1#8]) (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    MemoOKP interp S g P p ∧ gamma interp S g p = (if b then [1#8] else [0#8]) ∧
      0 < (gamma interp S g p).length := by
  obtain ⟨ba, _, hba, hser⟩ := bool_serialize_singleton_head b
  rw [hser, List.mem_singleton] at hp; subst hp
  cases b <;>
  · simp only [Bool.false_eq_true, ↓reduceIte] at hba ⊢; subst hba
    exact ⟨memoP_lit_of hQ (by assumption), by unfold gamma; rw [gamma'_literalToBytes]; rfl,
      by unfold gamma; rw [gamma'_literalToBytes]; decide⟩

theorem memoP_mem_slowNat_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (h0 : Q [0#8]) (h1 : Q [1#8]) :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      MemoOKP interp S g P p ∧ 0 < (gamma interp S g p).length
  | 0, _, hp => by
    rw [slowNat_serialize_zero] at hp
    have h := memoP_mem_bool_of (interp := interp) (S := S) (g := g) hQ h0 h1 false hp
    exact ⟨h.1, h.2.2⟩
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    exact (List.mem_append.mp hp).elim
      (fun h => let r := memoP_mem_bool_of (interp := interp) (S := S) (g := g) hQ h0 h1 true h
        ⟨r.1, r.2.2⟩)
      (memoP_mem_slowNat_of hQ h0 h1 n)

theorem memoP_mem_slowString_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (h0 : Q [0#8]) (h1 : Q [1#8]) {str : String}
    (hstr : Q (ofByteArray str.toUTF8)) (hne : 0 < (ofByteArray str.toUTF8).length) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize str) :
    MemoOKP interp S g P p ∧ 0 < (gamma interp S g p).length := by
  rw [slowString_serialize_eq] at hp
  rcases List.mem_append.mp hp with h_len | h_str
  · exact memoP_mem_slowNat_of hQ h0 h1 _ h_len
  · rcases List.mem_singleton.mp h_str with rfl
    exact ⟨memoP_lit_of hQ hstr, by unfold gamma; rw [gamma'_literalToBytes]; exact hne⟩

theorem memoP_mem_uint32_small_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (hU : ∀ u, IsU32Small u → Q u) {x : UInt32} (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    MemoOKP interp S g P p ∧ ∃ u : HwBytes, IsU32Small u ∧ gamma interp S g p = u := by
  obtain ⟨ba, _, hba, hser⟩ := uint32_serialize_singleton_head x hx
  rw [hser, List.mem_singleton] at hp; subst hp
  have hu : IsU32Small (ofByteArray ba) := by rcases hba with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨memoP_lit_of hQ (hU _ hu), _, hu, by unfold gamma; rw [gamma'_literalToBytes]; rfl⟩

private theorem memoP_slowNatTail_1 (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (hEmp : Q []) (h0 : Q [0#8]) (h1 : Q [1#8]) (h10 : Q [1#8, 0#8]) :
    let s := _root_.Comparse.concatPrefixes
      ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize 1)
      (_root_.Comparse.BytesLike.empty : DY.Bytes)
    MemoOKP interp S g P s ∧ gamma interp S g s = [1#8, 0#8] := by
  obtain ⟨bat, _, _, hbt⟩ := bool_serialize_singleton_head true
  obtain ⟨baf, _, _, hbf⟩ := bool_serialize_singleton_head false
  have hpt := memoP_mem_bool_of (interp := interp) (S := S) (g := g) hQ h0 h1 true
    (by rw [hbt]; exact List.mem_singleton.mpr rfl)
  have hpf := memoP_mem_bool_of (interp := interp) (S := S) (g := g) hQ h0 h1 false
    (by rw [hbf]; exact List.mem_singleton.mpr rfl)
  have hemp_m : MemoOKP interp S g P (_root_.Comparse.BytesLike.empty : DY.Bytes) :=
    memoP_lit_of hQ (ba := .empty) hEmp
  have hemp_g : gamma interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
    change (gamma' interp S g (DY.Literal.literalToBytes .empty)).bytes = []
    rw [gamma'_literalToBytes]; rfl
  dsimp only
  rw [slowNat_serialize_succ, slowNat_serialize_zero, hbt, hbf]
  simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
  have hg1 : gamma interp S g (DY.Concat.concat (DY.Literal.literalToBytes baf)
      (_root_.Comparse.BytesLike.empty : DY.Bytes)) = [0#8] := by
    rw [gamma_concat, hpf.2.1, hemp_g]; rfl
  exact ⟨memoP_concat_of hQ hpt.1 (memoP_concat_of hQ hpf.1 hemp_m (by rw [hpf.2.1, hemp_g]; exact h0))
      (by rw [hpt.2.1, hg1]; exact h10), by rw [gamma_concat, hpt.2.1, hg1]; rfl⟩

theorem memoP_recvTailTerm_0_1_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (hEmp : Q []) (h0 : Q [0#8]) (h1 : Q [1#8]) (h10 : Q [1#8, 0#8])
    (hU : ∀ u, IsU32Small u → Q u) (hU10 : ∀ u, IsU32Small u → Q (u ++ [1#8, 0#8]))
    (rk ck : DY.Bytes) :
    let c : RecvChain := { ratchetKey := rk, chainKey := ck, index := 0, rIdx := 1 }
    MemoOKP interp S g P (recvTailTerm c) ∧
      ∃ u : HwBytes, IsU32Small u ∧ gamma interp S g (recvTailTerm c) = u ++ [1#8, 0#8] := by
  dsimp only [recvTailTerm]
  obtain ⟨_, _, _, hu0⟩ := uint32_serialize_singleton_head 0 (Or.inl rfl)
  obtain ⟨hs0, u, hu, hg0⟩ := memoP_mem_uint32_small_of (interp := interp) (S := S) (g := g)
    hQ hU (x := 0) (Or.inl rfl) (by rw [hu0]; exact List.mem_singleton.mpr rfl)
  obtain ⟨hst, hgt⟩ := memoP_slowNatTail_1 (interp := interp) (S := S) (g := g) hQ hEmp h0 h1 h10
  rw [hu0, List.singleton_append, concatPrefixes_cons]
  exact ⟨memoP_concat_of hQ hs0 hst (by rw [hg0, hgt]; exact hU10 u hu),
    u, hu, by rw [gamma_concat, hg0, hgt]⟩

theorem memoP_recvTailTerm_1_2_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (hEmp : Q []) (h0 : Q [0#8]) (h1 : Q [1#8]) (h10 : Q [1#8, 0#8]) (h110 : Q [1#8, 1#8, 0#8])
    (hU : ∀ u, IsU32Small u → Q u) (hU110 : ∀ u, IsU32Small u → Q (u ++ [1#8, 1#8, 0#8]))
    (rk ck : DY.Bytes) :
    let c : RecvChain := { ratchetKey := rk, chainKey := ck, index := 1, rIdx := 2 }
    MemoOKP interp S g P (recvTailTerm c) ∧
      ∃ u : HwBytes, IsU32Small u ∧ gamma interp S g (recvTailTerm c) = u ++ [1#8, 1#8, 0#8] := by
  dsimp only [recvTailTerm]
  obtain ⟨_, _, _, hu1⟩ := uint32_serialize_singleton_head 1 (Or.inr (Or.inl rfl))
  obtain ⟨bat, _, _, hbt⟩ := bool_serialize_singleton_head true
  obtain ⟨hs1, u, hu, hg1⟩ := memoP_mem_uint32_small_of (interp := interp) (S := S) (g := g)
    hQ hU (x := 1) (Or.inr (Or.inl rfl)) (by rw [hu1]; exact List.mem_singleton.mpr rfl)
  have hpt := memoP_mem_bool_of (interp := interp) (S := S) (g := g) hQ h0 h1 true
    (by rw [hbt]; exact List.mem_singleton.mpr rfl)
  obtain ⟨hst, hgt⟩ := memoP_slowNatTail_1 (interp := interp) (S := S) (g := g) hQ hEmp h0 h1 h10
  rw [hu1, slowNat_serialize_succ, hbt]
  simp only [List.cons_append, List.nil_append, concatPrefixes_cons]
  have hgt3 : gamma interp S g (DY.Concat.concat (DY.Literal.literalToBytes bat)
      (_root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize 1)
        (_root_.Comparse.BytesLike.empty : DY.Bytes))) = [1#8, 1#8, 0#8] := by
    rw [gamma_concat, hpt.2.1, hgt]; rfl
  exact ⟨memoP_concat_of hQ hs1
      (memoP_concat_of hQ hpt.1 hst (by rw [hpt.2.1, hgt]; exact h110))
      (by rw [hg1, hgt3]; exact hU110 u hu), u, hu, by rw [gamma_concat, hg1, hgt3]⟩

theorem memoP_concatPrefixes_strict_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ p ∈ ps, MemoOKP interp S g P p ∧ 0 < (gamma interp S g p).length)
    (hs : MemoOKP interp S g P s)
    (hstrict : ∀ bs, (gamma interp S g s).length < bs.length → gamma interp S g s <:+ bs → Q bs) :
    MemoOKP interp S g P (_root_.Comparse.concatPrefixes ps s) ∧
      gamma interp S g s <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s) := by
  induction ps with
  | nil => rw [concatPrefixes_nil]; exact ⟨hs, List.suffix_rfl⟩
  | cons p ps ih =>
    rw [concatPrefixes_cons]
    obtain ⟨hrest, hsuf⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    obtain ⟨hp_safe, hp_pos⟩ := hps p List.mem_cons_self
    have hsuf' := hsuf.trans (List.suffix_append (gamma interp S g p) _)
    have hlt : (gamma interp S g s).length <
        (gamma interp S g p ++ gamma interp S g (_root_.Comparse.concatPrefixes ps s)).length := by
      have := hsuf.length_le; rw [List.length_append]; omega
    exact ⟨memoP_concat_of hQ hp_safe hrest (hstrict _ hlt hsuf'), by rw [gamma_concat]; exact hsuf'⟩

theorem memoP_serialize_local_pqxdh_of (hQ : ∀ x, assumedInjective x.1 = false → Q x.2.2 → P x)
    (h0 : Q [0#8]) (h1 : Q [1#8]) (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : Q (ofByteArray ls.participant.toUTF8))
    (hpne : 0 < (ofByteArray ls.participant.toUTF8).length)
    (hsk : MemoOKP interp S g P ls.state.sk)
    (hstrict : ∀ bs, (gamma interp S g ls.state.sk).length < bs.length →
      gamma interp S g ls.state.sk <:+ bs → Q bs) :
    MemoOKP interp S g P (DY.Comparse.serialize ls) := by
  rw [serialize_local_pqxdh_eq_bridge ls]
  refine (memoP_concatPrefixes_strict_of hQ _ (fun p hp => ?_) hsk hstrict).1
  rcases List.mem_append.mp hp with hs | hb
  · exact memoP_mem_slowString_of hQ h0 h1 hpart hpne hs
  · rcases List.mem_append.mp hb with hb1 | hb2 <;>
    · have h := memoP_mem_bool_of (interp := interp) (S := S) (g := g) hQ h0 h1 _ (by assumption)
      exact ⟨h.1, h.2.2⟩

end WithQ

theorem memoP_trState_of_anchor {ls : DY.PersistentLocalState.LocalState TRState}
    (hanc : ∀ x, assumedInjective x.1 = false →
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) <:+ x.2.2 → P x)
    (hroots : ∀ p ∈ trStateProxyRoots ls, MemoOKP interp S g P p) :
    MemoOKP interp S g P (DY.Comparse.serialize ls) := fun x hx =>
  (serialize_localTR_memo interp S g ls hx).elim
    (fun ⟨p, hp, hxp⟩ => hroots p hp x hxp) (fun ⟨hinj, hsfx⟩ => hanc x hinj hsfx)

end DagCore

/-! ## 3. Suffix Exclusion & Generic 3-Way DAG `¬ MemoCollisionOn` Refutation -/

theorem drop_suffix_eq {sfx bs : HwBytes} (hsfx : sfx <:+ bs) :
    bs.drop (bs.length - sfx.length) = sfx := by
  obtain ⟨l, rfl⟩ := hsfx
  rw [show (l ++ sfx).length - sfx.length = l.length by simp, List.drop_left]

private theorem notAnyAi_of_suffix_check {dagSize : Nat} {aiOf : Nat → Bool}
    {bytesOf : Nat → HwBytes} {sfx bs : HwBytes} (chk : Nat → Bool)
    (h : ((List.range dagSize).all fun id =>
      !aiOf id || !(chk (bytesOf id).length &&
        ((bytesOf id).drop ((bytesOf id).length - sfx.length) == sfx))) = true)
    (hchk : chk bs.length = true) (hsfx : sfx <:+ bs) :
    ((List.range dagSize).all fun id => !aiOf id || !(bs == bytesOf id)) = true := by
  rw [List.all_eq_true]; intro id hid
  have hall := List.all_eq_true.mp h id hid
  cases hai : aiOf id
  · simp
  · simp only [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hall ⊢
    rw [beq_eq_false_iff_ne]; rintro rfl; simp [hchk, drop_suffix_eq hsfx] at hall

theorem notAnyAi_of_noAiSuffix {dagSize : Nat} {aiOf : Nat → Bool} {bytesOf : Nat → HwBytes}
    {sfx bs : HwBytes}
    (h : ((List.range dagSize).all fun id =>
      !aiOf id || !(decide (sfx.length ≤ (bytesOf id).length) &&
        ((bytesOf id).drop ((bytesOf id).length - sfx.length) == sfx))) = true)
    (hsfx : sfx <:+ bs) :
    ((List.range dagSize).all fun id => !aiOf id || !(bs == bytesOf id)) = true :=
  notAnyAi_of_suffix_check (fun n => decide (sfx.length ≤ n)) h
    (decide_eq_true hsfx.length_le) hsfx

theorem notAnyAi_of_noStrictAiSuffix {dagSize : Nat} {aiOf : Nat → Bool} {bytesOf : Nat → HwBytes}
    {sfx bs : HwBytes}
    (h : ((List.range dagSize).all fun id =>
      !aiOf id || !(decide (sfx.length < (bytesOf id).length) &&
        ((bytesOf id).drop ((bytesOf id).length - sfx.length) == sfx))) = true)
    (hlt : sfx.length < bs.length) (hsfx : sfx <:+ bs) :
    ((List.range dagSize).all fun id => !aiOf id || !(bs == bytesOf id)) = true :=
  notAnyAi_of_suffix_check (fun n => decide (sfx.length < n)) h (decide_eq_true hlt) hsfx

theorem not_suffix_0100_of_drop_ne {bs : HwBytes}
    (h : (decide (2 ≤ bs.length) && (bs.drop (bs.length - 2) == [0x01#8, 0x00#8])) = false) :
    ¬ ([0x01#8, 0x00#8] <:+ bs) := fun hsfx => by
  have h2 : 2 ≤ bs.length := hsfx.length_le
  have hd : bs.drop (bs.length - 2) = [0x01#8, 0x00#8] := drop_suffix_eq hsfx
  simp [h2, hd] at h

/-- Generic 3-way DAG memo-entry safety predicate. -/
@[expose] def DagSafeEntry3 (pts : List DY.Bytes) (dagSize : Nat)
    (shapeOf : Nat → DY.Bytes) (bytesOf : Nat → HwBytes) (aiOf : Nat → Bool)
    (PtP NonAiP : HwBytes → Prop) (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ PtP x.2.2) ∨
  (assumedInjective x.1 = false ∧ NonAiP x.2.2) ∨
  (∃ id < dagSize, x.2.1 = shapeOf id ∧ x.2.2 = bytesOf id ∧
    (assumedInjective x.1 = true → aiOf id = true))

theorem dagSafeEntry3_pair_no_collision {pts : List DY.Bytes} {dagSize : Nat}
    {shapeOf : Nat → DY.Bytes} {bytesOf : Nat → HwBytes} {aiOf : Nat → Bool}
    {PtP NonAiP : HwBytes → Prop} {known : DY.Bytes → Prop}
    {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes}
    (hPtVsAi : ∀ {id}, id < dagSize → aiOf id = true → ∀ {bs}, PtP bs → bs ≠ bytesOf id)
    (hNonAiVsAi : ∀ {id}, id < dagSize → aiOf id = true → ∀ {bs}, NonAiP bs → bs ≠ bytesOf id)
    (hNoColl : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
      (aiOf id₁ = true ∨ aiOf id₂ = true) → bytesOf id₁ = bytesOf id₂ → id₁ = id₂)
    (hs₁ : DagSafeEntry3 pts dagSize shapeOf bytesOf aiOf PtP NonAiP x₁)
    (hs₂ : DagSafeEntry3 pts dagSize shapeOf bytesOf aiOf PtP NonAiP x₂)
    (hsh : x₁.2.1 ≠ x₂.2.1)
    (hinj : assumedInjective x₁.1 = true ∨ assumedInjective x₂.1 = true)
    (hpt₁ : x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjective x₂.1 = true ∧ ¬ known x₂.1)
    (hpt₂ : x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjective x₁.1 = true ∧ ¬ known x₁.1)
    (hbytes : x₁.2.2 = x₂.2.2) : False := by
  rcases hs₁ with ⟨hm₁, hb₁⟩ | ⟨hn₁, hni₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hn₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · exact (hpt₁ hm₁).1 hm₂
    · exact Bool.noConfusion ((hpt₁ hm₁).2.1.symm.trans hn₂)
    · exact hPtVsAi hid₂ (hai₂ (hpt₁ hm₁).2.1) hb₁ (hbytes.trans hb₂)
  · have ha₂ : assumedInjective x₂.1 = true :=
      hinj.elim (fun h => Bool.noConfusion (h.symm.trans hn₁)) id
    rcases hs₂ with ⟨hm₂, _⟩ | ⟨hn₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · exact Bool.noConfusion ((hpt₂ hm₂).2.1.symm.trans hn₁)
    · exact Bool.noConfusion (ha₂.symm.trans hn₂)
    · exact hNonAiVsAi hid₂ (hai₂ ha₂) hni₁ (hbytes.trans hb₂)
  · rcases hs₂ with ⟨hm₂, hb₂⟩ | ⟨hn₂, hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩
    · exact hPtVsAi hid₁ (hai₁ (hpt₂ hm₂).2.1) hb₂ (hbytes.symm.trans hb₁)
    · have ha₁ : assumedInjective x₁.1 = true :=
        hinj.elim id (fun h => Bool.noConfusion (h.symm.trans hn₂))
      exact hNonAiVsAi hid₁ (hai₁ ha₁) hni₂ (hbytes.symm.trans hb₁)
    · have hideq := hNoColl id₁ hid₁ id₂ hid₂
        (hinj.elim (Or.inl ∘ hai₁) (Or.inr ∘ hai₂)) (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq; exact hsh (hsh₁.trans hsh₂.symm)

section Coll
variable {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {g : Ghost} {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}

theorem not_memoCollisionOn_of_dag3Way
    {newTerms newPts : List DY.Bytes} {dagSize : Nat}
    {shapeOf : Nat → DY.Bytes} {bytesOf : Nat → HwBytes} {aiOf : Nat → Bool}
    {PtP NonAiP : HwBytes → Prop}
    (hPtVsAi : ∀ {id}, id < dagSize → aiOf id = true → ∀ {bs}, PtP bs → bs ≠ bytesOf id)
    (hNonAiVsAi : ∀ {id}, id < dagSize → aiOf id = true → ∀ {bs}, NonAiP bs → bs ≠ bytesOf id)
    (hNoColl : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
      (aiOf id₁ = true ∨ aiOf id₂ = true) → bytesOf id₁ = bytesOf id₂ → id₁ = id₂)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      MemoOKP interp S g (DagSafeEntry3 (plaintextTerms vis ++ newPts) dagSize shapeOf bytesOf aiOf PtP NonAiP) t)
    (hNew : ∀ t ∈ newTerms,
      MemoOKP interp S g (DagSafeEntry3 (plaintextTerms vis ++ newPts) dagSize shapeOf bytesOf aiOf PtP NonAiP) t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
  have hs₂ := (List.mem_append.mp hx₂_raw).elim
    (fun h => let ⟨t, ht, hx⟩ := List.mem_flatMap.mp h; hPref t ht x₂ hx)
    (fun h => let ⟨t, ht, hx⟩ := List.mem_flatMap.mp h; hNew t ht x₂ hx)
  exact dagSafeEntry3_pair_no_collision hPtVsAi hNonAiVsAi hNoColl (hNew t₁ ht₁ x₁ hmx₁)
    hs₂ hsh hinj hpt₁ hpt₂ hbytes

theorem not_memoCollisionOn_of_dag3Way_split
    {pts newTerms : List DY.Bytes} {dagSize : Nat}
    {shapeOf : Nat → DY.Bytes} {bytesOf : Nat → HwBytes} {aiOf : Nat → Bool}
    {PtP NonAiP : HwBytes → Prop}
    (hPtVsAi : ∀ {id}, id < dagSize → aiOf id = true → ∀ {bs}, PtP bs → bs ≠ bytesOf id)
    (hNonAiVsAi : ∀ {id}, id < dagSize → aiOf id = true → ∀ {bs}, NonAiP bs → bs ≠ bytesOf id)
    (hNoColl : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
      (aiOf id₁ = true ∨ aiOf id₂ = true) → bytesOf id₁ = bytesOf id₂ → id₁ = id₂)
    (hpts : plaintextTerms vis = pts)
    (hsend : ∀ t ∈ (vis.filter (·.kind == .send)).flatMap (·.terms),
      MemoOKP interp S g (DagSafeEntry3 pts dagSize shapeOf bytesOf aiOf PtP NonAiP) t)
    (hsts : ∀ ls ∈ storedStates r tr,
      MemoOKP interp S g (DagSafeEntry3 pts dagSize shapeOf bytesOf aiOf PtP NonAiP) (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr,
      MemoOKP interp S g (DagSafeEntry3 pts dagSize shapeOf bytesOf aiOf PtP NonAiP) t)
    (hpt_safe : ∀ t ∈ pts,
      MemoOKP interp S g (DagSafeEntry3 pts dagSize shapeOf bytesOf aiOf PtP NonAiP) t)
    (hnew : ∀ t ∈ newTerms,
      MemoOKP interp S g (DagSafeEntry3 pts dagSize shapeOf bytesOf aiOf PtP NonAiP) t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms [] := by
  have hpts' : plaintextTerms vis ++ [] = pts := by rw [hpts, List.append_nil]
  refine not_memoCollisionOn_of_dag3Way hPtVsAi hNonAiVsAi hNoColl ?_ (by rw [hpts']; exact hnew)
  rw [hpts']; intro t ht; dsimp only [prefixTerms, principalTerms] at ht; rw [hpts] at ht
  simp only [List.mem_append, List.mem_map] at ht
  rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
  exacts [hsend t hsnd, hsts ls hls, hsec t hsc, hpt_safe t hpt]

theorem not_memoCollisionOn_of_dagSafeEntry2
    {newTerms newPts : List DY.Bytes} {dagSize : Nat}
    {shapeOf : Nat → DY.Bytes} {bytesOf : Nat → HwBytes} {aiOf : Nat → Bool}
    (hAiLen : ∀ {id}, id < dagSize → aiOf id = true → 8 ≤ (bytesOf id).length)
    (hNo0100 : ∀ {id}, id < dagSize → aiOf id = true → ¬ ([0x01#8, 0x00#8] <:+ bytesOf id))
    (hNoColl : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
      (aiOf id₁ = true ∨ aiOf id₂ = true) → bytesOf id₁ = bytesOf id₂ → id₁ = id₂)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      MemoOKP interp S g (DagSafeEntry3 (plaintextTerms vis ++ newPts) dagSize shapeOf bytesOf aiOf
        (fun bs => bs.length < 8) (fun bs => bs.length < 8 ∨ [0x01#8, 0x00#8] <:+ bs)) t)
    (hNew : ∀ t ∈ newTerms,
      MemoOKP interp S g (DagSafeEntry3 (plaintextTerms vis ++ newPts) dagSize shapeOf bytesOf aiOf
        (fun bs => bs.length < 8) (fun bs => bs.length < 8 ∨ [0x01#8, 0x00#8] <:+ bs)) t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts :=
  not_memoCollisionOn_of_dag3Way
    (fun {_} hid hai {_} hlt heq => by have := hAiLen hid hai; rw [heq] at hlt; omega)
    (fun {_} hid hai {_} hni heq => hni.elim
      (fun hlt => by have := hAiLen hid hai; rw [heq] at hlt; omega)
      (fun hsfx => hNo0100 hid hai (heq ▸ hsfx)))
    hNoColl hPref hNew

end Coll

end Symbolic.BugInjection.Proofs.Common.RealDagTermKit
